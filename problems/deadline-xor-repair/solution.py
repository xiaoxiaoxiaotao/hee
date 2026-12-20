"""Deadline-constrained XOR repair synthesis."""

SOLVER = "@xiaoxiaoxiaotao"
HARNESS = "antigravity, devin"
MODEL = "gemini-4-neon, swe-2.1-max"
REASONING_EFFORT = "high, default"
METHOD = "Lazy-heap greedy XOR synthesis with sparse S_b pseudo-rows, static criticality, 3-for-2 rewrites, and pruning."

import heapq
from itertools import combinations

CFG = (
    "2.5 0.2 0.5 6 0.5 3 0 0;2 0.08 1.5 6 1 0 0.3 1;"
    "0.5 0.1 1 1.5 0.25 3 0.3 2;2.6 0.217 0.15 7.37 1.09 3 0.1 1;"
    "2.05 0.12 2.22 7.54 0.31 2 0.1 3;2.56 0.22 0.23 4.85 1.25 1 0.2 1;"
    "2.87 0.123 1.11 3.3 0.25 0 0.2 0;2.5 0.15 1 3 1.5 2 0.1 0;"
    "2 0.08 2 2 0.4 0 0.1 1;3.74 0.176 1.67 3.97 0.12 0 0.1 2;"
    "2.86 0.123 2.35 3.69 1.15 4 0.1 3;1.48 0.14 1.15 4.98 1.85 2 0.1 2;"
    "3.02 0.176 1.53 3.03 0.58 4 0 0;2 0.05 1.5 4 0.25 0 0.3 0;"
    "2 0.1 1 2 0.5 2 0.1 2;0.94 0.062 1.02 4.63 1.98 0 0 0;"
    "2.38 0.006 2.32 4.04 0.88 2 0.2 0;3.35 0.142 1.31 5.01 0.36 1 0.1 0;"
    "2.05 0.12 2.22 7.54 0.31 2 0.3 2;0.5 0.1 1 1.5 0.25 3 0.2 0;"
    "0.5 0.2 0.25 6 0.4 3 0.1 1"
)


def one(inp, pw, we, sp, ps, cr, pe, nz, sd, pr0, t0, wr0, state):
    cost = [1 << t for t in inp["arrivals"]]
    terms = [x.copy() for x in t0]
    pcap = 2 ** ((sum(cost[8 * y] for y in range(7)) - 1).bit_length() + pe)
    cap = [1 << d for d in inp["deadlines"]] + [pcap] * 8
    slack = [c - sum(cost[i] for i in row) for row, c in zip(terms, cap)]
    roww = [1 + cr * 32 / (slack[r] + 1) for r in range(16)]
    gates = []
    ex = [1 << i for i in range(64)]
    emap = {1 << i: i for i in range(64)}
    wr = wr0.copy()
    pr = pr0.copy()
    heap = []
    hscore = {}
    dirty = set()
    denc = {}
    lv = 0
    inv = [1 / (x + 1) for x in slack]

    def merge(a, b):
        z = len(cost)
        e = ex[a] ^ ex[b]
        cost.append(2 * max(cost[a], cost[b]))
        ex.append(e)
        gates.append([a, b])
        wr.append(0)
        emap[e] = z
        return z

    def calc(key, rm):
        nonlocal lv
        i = key >> 12
        j = key & 4095
        dw = abs(cost[i] - cost[j])
        vm = 0
        eff = 0.0
        bur = 0.0
        m = rm
        while m:
            q = m & -m
            r = q.bit_length() - 1
            m ^= q
            if dw <= slack[r]:
                vm |= q
                bur += inv[r]
                eff += roww[r] if r < 16 else ps
        if not vm:
            return -1e100
        lv = vm
        paired = (vm & (vm >> 8) & 255).bit_count()
        de = denc.get(dw)
        if de is None:
            de = denc[dw] = (1 + dw) ** we
        sc = (eff + pw * paired) / de - sp * dw * bur
        if nz:
            z = (key * 11400714819323198485 + int(sd) * 1442695040888963407 + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
            sc += nz * (((z >> 8) & 65535) / 65535 - 0.5)
        return sc

    def push(key):
        rm = pr.get(key, 0)
        if rm:
            sc = calc(key, rm)
            if sc > hscore.get(key, -1e100):
                hscore[key] = sc
                heapq.heappush(heap, (-sc, key))

    def upd(a, b, bit, on):
        key = (a << 12) | b if a < b else (b << 12) | a
        old = pr.get(key, 0)
        ne = (old | bit) if on else (old & ~bit)
        if ne:
            pr[key] = ne
            if on:
                dirty.add(key)
        else:
            del pr[key]
            hscore.pop(key, None)

    def rep(r, a, b, k):
        row = terms[r]
        bit = 1 << r
        row.remove(a)
        row.remove(b)
        for u in row:
            upd(u, a, bit, False)
            upd(u, b, bit, False)
            upd(u, k, bit, True)
        upd(a, b, bit, False)
        row.add(k)
        if r < 16:
            wr[a] &= ~bit
            wr[b] &= ~bit
            wr[k] |= bit

    for key in pr:
        push(key)

    def prow(r, on):
        bit = 1 << r
        for aa, bb in combinations(terms[r], 2):
            upd(aa, bb, bit, on)

    def apply_rw(r, new, dl):
        nonlocal rem
        old = terms[r]
        bit = 1 << r
        red = len(old) - len(new)
        prow(r, False)
        terms[r] = new
        prow(r, True)
        for z in old - new:
            wr[z] &= ~bit
        for z in new - old:
            wr[z] |= bit
        slack[r] -= dl
        inv[r] = 1 / (slack[r] + 1)
        rem -= red

    def try_rw(w):
        ga, gb = gates[w - 64]
        rb = wr[ga] | wr[gb]
        while rb:
            q = rb & -rb
            r = q.bit_length() - 1
            rb ^= q
            row = terms[r]
            best = None
            opts = ((ga, gb),) * (ga in row) + ((gb, ga),) * (gb in row)
            for a, b in combinations(list(row), 2):
                for pth, oth in opts:
                    if pth == a or pth == b:
                        continue
                    need = ex[a] ^ ex[b] ^ ex[oth]
                    if need:
                        vv = emap.get(need)
                        if vv in (None, w, pth, a, b):
                            continue
                        red = 2 if vv in row else 1
                        extra = -cost[vv] if vv in row else cost[vv]
                    else:
                        vv, red, extra = None, 2, 0
                    dl = cost[w] + extra - cost[pth] - cost[a] - cost[b]
                    if dl <= slack[r] and (best is None or red > best[0]):
                        best = (red, dl, pth, a, b, vv)
            if best is not None:
                _, dl, pth, a, b, vv = best
                new = row - {pth, a, b} | {w}
                if vv is not None:
                    new ^= {vv}
                apply_rw(r, new, dl)

    rem = sum(len(x) - 1 for x in terms[:16])
    while rem > 0 and heap:
        while heap:
            ns, key = heapq.heappop(heap)
            upp = -ns
            if hscore.get(key) != upp:
                continue
            rm = pr.get(key, 0)
            if not rm:
                hscore.pop(key, None)
                continue
            lv = 0
            sc = calc(key, rm)
            if sc == upp:
                break
            hscore[key] = sc
            if sc > -1e90:
                heapq.heappush(heap, (-sc, key))
        else:
            break
        a = key >> 12
        b = key & 4095
        k = merge(a, b)
        dw = abs(cost[a] - cost[b])
        vm = lv
        while vm:
            q = vm & -vm
            r = q.bit_length() - 1
            vm ^= q
            rep(r, a, b, k)
            slack[r] -= dw
            inv[r] = 1 / (slack[r] + 1)
            if r < 16:
                rem -= 1
        try_rw(k)
        while dirty:
            push(dirty.pop())
        if len(gates) >= 64 and not len(gates) % 16:
            direct = sum(1 for z in range(64, len(cost)) if wr[z] & 65535)
            sh = sum(max(0, (rmx & 65535).bit_count() - 1) for rmx in pr.values())
            if len(gates) + direct + 2 * rem - 0.3 * sh > 2 * state[0] + (rem >> 6):
                return None

    outputs = [next(iter(terms[r])) for r in range(16)]
    use = sum(1 << x for x in outputs)
    for z in range(len(gates) - 1, -1, -1):
        if use >> (64 + z) & 1:
            a, b = gates[z]
            use |= 1 << a | 1 << b
    mp = list(range(len(cost)))
    ng = []
    for z, (a, b) in enumerate(gates):
        if use >> (64 + z) & 1:
            mp[64 + z] = 64 + len(ng)
            ng.append([mp[a], mp[b]])
    state[0] = min(state[0], len(ng))
    return {"gates": ng, "outputs": [mp[x] for x in outputs]}


def solve(inp):
    prows = [0x1010101010101 << z for z in range(8)]
    t0 = [set(i for i in range(64) if m & (1 << i)) for m in list(inp["targets"]) + prows]
    pr0 = {}
    wr0 = [0] * 64
    for r, row in enumerate(t0):
        bit = 1 << r
        if r < 16:
            for z in row:
                wr0[z] |= bit
        for aa, bb in combinations(row, 2):
            key = (aa << 12) | bb if aa < bb else (bb << 12) | aa
            pr0[key] = pr0.get(key, 0) | bit
    state = [999]
    return min(
        (one(inp, *map(float, q.split()), pr0, t0, wr0, state) for q in CFG.split(";")),
        key=lambda x: len(x["gates"]) if x else 999,
    )
