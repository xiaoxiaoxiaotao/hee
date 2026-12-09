SOLVER = "@xiaoxiaoxiaotao"
HARNESS = "antigravity, devin"
MODEL = "gemini-4-neon, swe-2.1-max"
REASONING_EFFORT = "high, default"
METHOD = "Blocked float32 Gram-cost construction and fused entropic warm-up, sparse Sinkhorn annealing, and mini-batched exact bitwise primal network simplex with full-support dual certification."

from numpy import (
    add, arange, argsort, asarray, concatenate, divide, empty_like, exp,
    flatnonzero, float32, frombuffer, fromstring, full, inf, log, maximum,
    minimum, ones, r_, searchsorted, sqrt, uint8, union1d, unpackbits, where,
    zeros,
)
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import breadth_first_order, minimum_spanning_tree


def _path(node, target, parent, sub):
    route = []
    while not (sub[node] & target):
        route.append(node)
        node = parent[node]
    return route


def _simplex(E, h, n, a, b, unit, B):
    k, ne = 2 * n, len(E)
    I, J = divmod(E, n)
    J += n
    T = (
        minimum_spanning_tree(csr_matrix((h - h.min() + 1, (I, J)), (k, k)))
        if B is None
        else csr_matrix((ones(len(B)), (B // n, B % n + n)), (k, k))
    )
    order, parent = breadth_first_order(T, 0, False)
    if len(order) < k:
        return None
    parent, order = parent.tolist(), order[1:].tolist()
    v = arange(1, k)
    p = asarray(parent[1:])
    basic = searchsorted(E, minimum(v, p) * n + maximum(v, p) - n)
    sub = [1 << idx for idx in range(k)]
    net = r_[a, -b] * 4294967296
    for w in reversed(order):
        pw = parent[w]
        sub[pw] |= sub[w]
        net[pw] += net[w]
    pol = where(v < n, 1, -1)
    q = net[1:] * pol
    bad = q < 0
    art = basic[bad]
    ta, he = r_[I, J[art]].tolist(), r_[J, I[art]].tolist()
    cost = r_[h, -h[art] + unit * 40]
    basic[bad] = ne + arange(len(art))
    pe = [-1] + basic.tolist()
    flow = zeros(len(cost))
    flow[basic] = abs(q)
    flow = flow.tolist()
    pot = r_[0.0, pol * (1 - 2 * bad) * cost[basic]]
    for w in order:
        pot[w] += pot[parent[w]]
    nb = k // 8
    for band in (0.16, 0.65, inf):
        ids = flatnonzero(h < band * unit)
        c, ii, jj = h[ids], I[ids], J[ids]
        while True:
            gap = c - pot[ii] + pot[jj]
            neg = flatnonzero(gap < -1e-11)
            if not len(neg):
                break
            for e in ids[neg[argsort(gap[neg])][:16]].tolist():
                s, t = ta[e], he[e]
                dd = h[e] - pot[s] + pot[t]
                if dd >= -1e-11:
                    continue
                A, Z = _path(s, 1 << t, parent, sub), _path(t, 1 << s, parent, sub)
                mv = [(w, 1 if he[pe[w]] == w else -1) for w in A] + [
                    (w, 1 if ta[pe[w]] == w else -1) for w in Z
                ]
                delta, leave = min((flow[pe[w]], w) for w, d in mv if d < 0)
                flow[e] = delta
                for w, d in mv:
                    flow[pe[w]] += d * delta
                mask = sub[leave]
                if leave in Z:
                    s, t, dd = t, s, -dd
                for w in A + Z:
                    sub[w] ^= mask
                w, side = s, 0
                while True:
                    nxt = parent[w]
                    sub[w], side = mask ^ side, sub[w] ^ mask
                    pe[w], e = e, pe[w]
                    parent[w] = t
                    if w == leave:
                        break
                    t, w = w, nxt
                add(pot, dd, where=unpackbits(frombuffer(mask.to_bytes(nb, "little"), uint8), bitorder="little").view(bool), out=pot)
    wt = asarray(flow[:ne])
    wt[art] -= flow[ne:]
    pos = wt != 0
    return E[pos], wt[pos] / 4294967296, pot


def solve(inp):
    x, y, a, b = map(inp.get, "xyab")
    n, d = len(a), x.shape[1]
    unit = sqrt(x.var() * y.var() * d) * n ** (-2 / d)
    x2, y2 = (x * x).sum(1), (y * y).sum(1)
    C = (-2 * x.astype("f")) @ y.astype("f").T
    eps = float32(3 * unit)
    z = C.reshape(-1, 64, n)
    z += x2.astype("f").reshape(-1, 64, 1)
    z += y2.astype("f")
    K = empty_like(C)
    divide(C, -eps, K)
    exp(K, K)
    v = ones(n, "f")
    ar, br = a.astype("f"), b.astype("f")
    for _ in range(3):
        u = ar / (K @ v)
        v = br / (K.T @ u)
    F, G = eps * log(u), eps * log(v)
    f, g = zeros((2, n))
    del K
    B = None
    sched = fromstring(".85 16 3 .25 20 2 .10 30 1.2 .03 45 .6 .012 65 .65 .003 100 .3", sep=" ").reshape(3, 2, 3)
    rng, one, buf = arange(n + 1), ones(n), full(n, inf)
    for epoch in range(9):
        f += F
        g += G
        z -= F.astype("f").reshape(-1, 64, 1)
        z -= G.astype("f")
        pad = float32(unit * (5.0 if epoch == 0 else 2.5))
        rp, sp = z.min(2)[:, :, None] + pad, z.min((0, 1)) + pad
        E = concatenate([flatnonzero(z[blk] < maximum(rp[blk], sp)) + blk * 64 * n for blk in range(len(z))])
        if B is not None:
            E = union1d(B, E)
        i, j = divmod(E, n)
        h = C.ravel()[E].astype(float)
        F, G = zeros((2, n))
        if epoch < 3:
            for factor, count, cut in sched[epoch]:
                ptr = searchsorted(i, rng)
                p0 = ptr[:-1]
                r = minimum.reduceat(h, p0)
                buf.fill(inf)
                minimum.at(buf, j, h - r[i])
                eps = unit * factor
                K = csr_matrix((exp((r[i] + buf[j] - h) / eps), j, ptr), (n, n))
                KT = K.T.tocsr()
                u = a / (K @ one)
                v = b / (KT @ u)
                for _ in range(int(count)):
                    uu = a / maximum(K @ v, 1e-90)
                    u = uu * sqrt(uu / u)
                    vv = b / maximum(KT @ u, 1e-90)
                    v = vv * sqrt(vv / v)
                du, dv = r + eps * log(u), buf + eps * log(v)
                F += du
                G += dv
                h -= du[i] + dv[j]
                r = minimum.reduceat(h, p0)
                buf.fill(inf)
                minimum.at(buf, j, h)
                keep = h < maximum(r[i], buf[j]) + cut * unit
                i, j, h = i[keep], j[keep], h[keep]
            continue
        h = ((x[i] - y[j]) ** 2).sum(1) - f[i] - g[j]
        res = _simplex(E, h, n, a, b, unit, B)
        if res is None:
            unit *= 2
            continue
        B, mass, P = res
        F, G = P[:n], -P[n:]
        U, V = f + F, g + G
        U2, V2 = U - x2, V - y2
        if min(mass) > 0 and all(
            (U2[st:st + 128, None] + V2 + 2 * x[st:st + 128] @ y.T).max() < 2e-11
            for st in range(0, n, 128)
        ):
            return {"source": B // n, "target": B % n, "mass": mass, "u": U, "v": V}
    raise ValueError("transport pricing stalled")
