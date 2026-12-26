import random

import numpy as np

SOLVER = "@xiaoxiaoxiaotao"
HARNESS = "antigravity, devin"
MODEL = "gemini-4-neon, swe-2.1-max"
REASONING_EFFORT = "high, default"

PAIRS = np.array(
    [(a, b) for a in range(64) for b in range(a + 1, 64)], dtype=np.int16
)
AA, BB = PAIRS[:, 0], PAIRS[:, 1]
RC = np.arange(64, dtype=np.int16)
ROWS, COLS = RC // 8, RC % 8
ADJ = ((ROWS[:, None] == ROWS[None, :])
       | (COLS[:, None] == COLS[None, :])).astype(np.int8)
np.fill_diagonal(ADJ, 0)
POP8 = np.bitwise_count(np.arange(256, dtype=np.uint8)).astype(np.int16)
BITR = 1 << np.arange(8)
BITMASK = (np.arange(256)[:, None] >> np.arange(8)) & 1
SRC = np.argsort(BITMASK == 0, axis=1, kind="stable").astype(np.int16)
OUTV = np.arange(8)[None, :] < BITMASK.sum(axis=1)[:, None]


def cost_rows(y):
    """Exact vector minimum-cover costs for compact nonempty row masks."""
    n, k = y.shape
    last = (1 << k) - 1
    unions = np.empty((last + 1, n), dtype=np.uint8)
    unions[0] = 0
    for sub in range(1, last + 1):
        bit = sub & -sub
        row = bit.bit_length() - 1
        np.bitwise_or(unions[sub ^ bit], y[:, row], out=unions[sub])
    counts = np.bitwise_count(unions)
    best = counts[last].astype(np.int16).copy()
    for sub in range(1, last + 1):
        cost = counts[last ^ sub] + int(POP8[sub])
        np.minimum(best, cost, out=best)
    return best


def cost_width(x, width):
    """Exact costs; widths seven and eight are analytic for eight-edge orders."""
    out = np.empty(len(x), dtype=np.int16)
    sel = np.nonzero(width <= 5)[0]
    if len(sel):
        out[sel] = cost_rows(np.ascontiguousarray(x[sel, :5]))
    sel = np.nonzero(width == 6)[0]
    if len(sel):
        out[sel] = cost_rows(np.ascontiguousarray(x[sel, :6]))
    sel = np.nonzero(width == 7)[0]
    if len(sel):
        z = x[sel, :7]
        isdouble = POP8[z] == 2
        double = z[isdouble]
        single_union = np.bitwise_or.reduce(np.where(isdouble, 0, z), axis=1)
        overlap = double & single_union
        out[sel] = POP8[single_union | double] - (overlap == 0)
    sel = np.nonzero(width == 8)[0]
    if len(sel):
        out[sel] = POP8[np.bitwise_or.reduce(x[sel], axis=1)]
    return out


def compact_rows(x):
    """Move nonzero row masks to the front with a 256-entry lookup table."""
    zmask = (x != 0) @ BITR
    compact = np.take_along_axis(x, SRC[zmask], axis=1)
    return compact * OUTV[zmask], POP8[zmask]


def qdeltas(tmat, pos, weight):
    """Co-occurrence improvement for every part swap."""
    ca = pos[AA]
    cb = pos[BB]
    return (tmat[AA, cb] - tmat[BB, cb] - tmat[AA, ca]
            + tmat[BB, ca] + 2 * weight[AA, BB] * ADJ[ca, cb]).astype(np.int32)


def prepare(inp):
    """Build incidence, co-occurrence weights, and padded swap events."""
    orders = inp["orders"]
    mat = np.zeros((128, 64), dtype=np.int16)
    for oi, order in enumerate(orders):
        mat[oi, order] = 1
    weight = mat.T @ mat
    np.fill_diagonal(weight, 0)
    inc = mat.T.astype(bool)
    base = np.arange(128, dtype=np.int16)
    enc = np.where(
        inc[AA] & ~inc[BB], base,
        np.where(inc[BB] & ~inc[AA], base + 128, 256)
    ).astype(np.int16)
    enc.sort(axis=1)
    pad = enc[:, :32]
    return orders, weight, pad


def build_state(pos, orders):
    """Build full row-bitmask states and their exact costs."""
    st = np.zeros((128, 8), dtype=np.uint8)
    for oi, order in enumerate(orders):
        cells = pos[order]
        np.add.at(st[oi], cells >> 3, (1 << (cells & 7)).astype(np.uint8))
    compact, width = compact_rows(st)
    costs = cost_width(compact, width).astype(np.int16)
    return st, costs, int(costs.sum())


def eval_swaps(pos, st, costs, ids, pad):
    """Exact total deltas of a batch of candidate swaps."""
    ids = np.asarray(ids, dtype=np.int64)
    events = pad[ids]
    keep = np.flatnonzero((events < 256).ravel())
    groups = (keep // 32).astype(np.int64)
    flat = events.ravel()[keep]
    oids = (flat & 127).astype(np.int64)
    ca = pos[AA[ids]][groups]
    cb = pos[BB[ids]][groups]
    old = np.where(flat >= 128, cb, ca)
    new = np.where(flat >= 128, ca, cb)
    ro = (old >> 3).astype(np.int64)
    co = (old & 7).astype(np.uint8)
    rn = (new >> 3).astype(np.int64)
    cn = (new & 7).astype(np.uint8)
    x = st[oids].copy()
    ar = np.arange(len(oids))
    x[ar, ro] ^= (1 << co).astype(np.uint8)
    x[ar, rn] |= (1 << cn).astype(np.uint8)
    compact, width = compact_rows(x)
    newcost = cost_width(compact, width).astype(np.int16)
    diff = newcost - costs[oids]
    delta = np.bincount(groups, weights=diff, minlength=len(ids)).astype(np.int16)
    return delta, (groups, oids, ro, co, rn, cn, newcost)


def apply_swap(pos, st, costs, idx, pick, exact, aux):
    """Apply one evaluated swap using its cached affected-order costs."""
    a, b = map(int, PAIRS[idx])
    c1 = int(pos[a])
    c2 = int(pos[b])
    groups, oids, ro, co, rn, cn, newcost = aux
    sel = np.flatnonzero(groups == pick)
    oo = oids[sel]
    st[oo, ro[sel]] ^= (1 << co[sel]).astype(np.uint8)
    st[oo, rn[sel]] |= (1 << cn[sel]).astype(np.uint8)
    costs[oo] = newcost[sel]
    pos[a], pos[b] = c2, c1
    return a, b, c1, c2, int(exact)


def solve(inp, iters=260, seed=4):
    """Return a tray layout via deterministic QAP-guided exact batch tabu."""
    orders, weight, pad = prepare(inp)
    rng = random.Random(seed)
    pos = np.arange(64, dtype=np.int16)

    # Briefly maximize same-row/column co-occurrence as a smooth surrogate.
    for _ in range(100):
        tmat = (weight @ ADJ[:, pos].T).astype(np.int16)
        delta = qdeltas(tmat, pos, weight)
        idx = int(delta.argmax())
        if delta[idx] <= 0:
            break
        a, b = map(int, PAIRS[idx])
        pos[a], pos[b] = pos[b], pos[a]

    st, costs, total = build_state(pos, orders)
    best = total
    bestpos = pos.copy()
    tmat = (weight @ ADJ[:, pos].T).astype(np.int16)
    npairs = len(PAIRS)
    tabu = np.zeros(npairs, dtype=np.int32)
    it = 0

    while it < iters:
        qdelta = qdeltas(tmat, pos, weight)
        chosen = np.argpartition(qdelta, -96)[-96:].tolist()
        chosen += rng.sample(range(npairs), 96)
        ids = np.array(chosen, dtype=np.int64)
        vals, aux = eval_swaps(pos, st, costs, ids, pad)
        # A small surrogate reward steers positive exact moves across plateaus.
        score = (vals.astype(np.float32) - 0.2 * qdelta[ids]).astype(np.int32)
        blocked = tabu[ids] > it
        score[blocked] = 10000
        if score.min() >= 10000:
            score = (vals.astype(np.float32) - 0.2 * qdelta[ids]).astype(np.int32)
        low = int(score.min())
        cand = np.flatnonzero(score == low)
        pick = int(cand[rng.randrange(len(cand))])
        idx = int(ids[pick])
        a, b, c1, c2, delta = apply_swap(
            pos, st, costs, idx, pick, vals[pick], aux
        )
        total += delta

        # Incrementally update the surrogate co-occurrence matrix.
        tmat += np.outer(weight[:, a] - weight[:, b], ADJ[:, c2] - ADJ[:, c1])

        tabu[idx] = it + 5
        if total < best:
            best = total
            bestpos = pos.copy()
        it += 1
    return [int(x) for x in bestpos]
