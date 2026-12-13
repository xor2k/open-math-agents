#!/usr/bin/env python3
"""
Rigorous exact-integer multi-type Galton-Watson branching-process lower bound
for the site percolation threshold of the simple cubic lattice Z^3:

    53/200 = 0.265 <= p_c^site(Z^3) <= 1/2

Method:
  1. Explore the open cluster C_0 of the origin via a 5-step BFS block expansion
     keeping an 18-site Ball-2 face-diagonal canonical window of already-decided
     vertices (modulo full O_h cubic symmetry of order 48).
  2. Peeling remaining frontier leaves sequentially updates the local decided mask
     by each peeled leaf's 6 neighbors (guaranteed revealed before subsequent
     leaves are explored), while forgetting decided sites outside the 18-site
     window strictly stochastically dominates |C_0|.
  3. At p = P/Q = 53/200, the exact expected-offspring matrix M(p) over all
     reachable canonical states is computed in exact big-integer arithmetic
     (scaled by Q^MAX_DEC, zero floating-point operations in the certificate) and
     certified strictly subcritical via an exact integer Collatz-Wielandt vector
     v > 0 satisfying M_int * v < Q^MAX_DEC * v entrywise, proving E_p[|C_0|] < inf
     and hence p_c^site(Z^3) >= 53/200.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product
import json
import sys

UNIT6 = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
RING1 = list(UNIT6)
FACE_DIAG = sorted(
    {
        (a[0] + b[0], a[1] + b[1], a[2] + b[2])
        for a in UNIT6
        for b in UNIT6
        if a[0] + b[0] or a[1] + b[1] or a[2] + b[2]
    }
    - {(2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, -2, 0), (0, 0, 2), (0, 0, -2)}
)
WINDOW = tuple(RING1 + FACE_DIAG)
WIN_IDX = {p: i for i, p in enumerate(WINDOW)}


def nbrs(p):
    x, y, z = p
    return (
        (x + 1, y, z),
        (x - 1, y, z),
        (x, y + 1, z),
        (x, y - 1, z),
        (x, y, z + 1),
        (x, y, z - 1),
    )


SYMS = tuple(
    tuple(
        WIN_IDX[(signs[0] * p[perm[0]], signs[1] * p[perm[1]], signs[2] * p[perm[2]])]
        for p in WINDOW
    )
    for perm in permutations((0, 1, 2))
    for signs in product((-1, 1), repeat=3)
)
R1_NBRS_IN_FD = tuple(
    tuple(WIN_IDX[q] for q in nbrs(WINDOW[i]) if q in WIN_IDX and WIN_IDX[q] >= 6)
    for i in range(6)
)


@lru_cache(maxsize=None)
def canon_raw(raw):
    fd_keep = 0
    for i in range(6):
        if not ((raw >> i) & 1):
            for j in R1_NBRS_IN_FD[i]:
                fd_keep |= 1 << j
    raw = (raw & 0x3F) | (raw & fd_keep)
    best = 1 << 20
    for perm in SYMS:
        m = 0
        for i in range(18):
            if (raw >> perm[i]) & 1:
                m |= 1 << i
        if m < best:
            best = m
    return best


GRID = 17
H = 8


def pid(x, y, z):
    return ((x + H) * GRID + (y + H)) * GRID + (z + H)


ORIGIN = pid(0, 0, 0)
N_OFFS = tuple(pid(dx, dy, dz) - ORIGIN for dx, dy, dz in UNIT6)
W_OFFS = tuple(pid(dx, dy, dz) - ORIGIN for dx, dy, dz in WINDOW)
NBR_BITS = {}
for _x in range(-7, 8):
    for _y in range(-7, 8):
        for _z in range(-7, 8):
            _p = pid(_x, _y, _z)
            _nb = 0
            for _d in N_OFFS:
                _nb |= 1 << (_p + _d)
            NBR_BITS[_p] = _nb


def canon_win_mask(dec_mask, center):
    raw = 0
    for i, d in enumerate(W_OFFS):
        if (dec_mask >> (center + d)) & 1:
            raw |= 1 << i
    return canon_raw(raw)


def peel_list(rem_list, cur_dec):
    rem = list(rem_list)
    leaves = []
    while rem:
        if len(rem) == 1:
            v = rem.pop()
        else:
            best_i = 0
            best_k = 7
            for i, u in enumerate(rem):
                k = 6 - (cur_dec & NBR_BITS[u]).bit_count()
                if k < best_k:
                    best_k = k
                    best_i = i
                    if k == 0:
                        break
            v = rem.pop(best_i)
        leaves.append(canon_win_mask(cur_dec, v))
        cur_dec |= NBR_BITS[v]
    return leaves, cur_dec


def main():
    P = 53
    Q = 200
    R = Q - P
    EXPAND_LIMIT = 5
    # Maximum total neighbors decided in a 5-step expansion: <= 6 + 4*5 = 26
    MAX_DEC = 30
    DENOM = Q**MAX_DEC

    pow_P = [P**k for k in range(MAX_DEC + 1)]
    pow_R = [R**k for k in range(MAX_DEC + 1)]
    pow_Q = [Q**k for k in range(MAX_DEC + 1)]

    SUBSETS = []
    for k in range(7):
        s = []
        for bits in range(1 << k):
            idx = tuple(i for i in range(k) if (bits >> i) & 1)
            no = len(idx)
            nc = k - no
            s.append((idx, no, pow_P[no] * pow_R[nc]))
        SUBSETS.append(s)

    root_m = 0
    queue = [root_m]
    seen = {root_m}
    rows_int = {}

    while queue:
        cm = queue.pop(0)
        init_dec = 1 << ORIGIN
        for i in range(18):
            if (cm >> i) & 1:
                init_dec |= 1 << (ORIGIN + W_OFFS[i])
        row = Counter()

        def dfs(front, dec_mask, exp_cnt, wt_num, tot_dec):
            lf = len(front)
            if lf == 0:
                return
            best_i = 0
            best_k = 7
            for i in range(lf):
                w = front[i]
                k = 6 - (dec_mask & NBR_BITS[w]).bit_count()
                if k < best_k:
                    best_k = k
                    best_i = i
                    if k == 0:
                        break
            w = front[best_i]
            rest = front[:best_i] + front[best_i + 1 :]
            undec = tuple(w + d for d in N_OFFS if not ((dec_mask >> (w + d)) & 1))
            new_dec = dec_mask | NBR_BITS[w]
            k = len(undec)

            if exp_cnt + 1 < EXPAND_LIMIT:
                if k == 0:
                    dfs(rest, new_dec, exp_cnt + 1, wt_num, tot_dec)
                else:
                    nt = tot_dec + k
                    for idx, no, mult in SUBSETS[k]:
                        chosen = tuple(undec[j] for j in idx)
                        dfs(rest + chosen, new_dec, exp_cnt + 1, wt_num * mult, nt)
            else:
                # Peel `rest` once (independent of subset of `undec`, probabilities sum to 1)
                rest_wt = wt_num * pow_Q[MAX_DEC - tot_dec]
                rest_leaves, dec_after_rest = peel_list(rest, new_dec)
                for lm in rest_leaves:
                    if lm not in seen:
                        seen.add(lm)
                        queue.append(lm)
                    row[lm] += rest_wt
                if k > 0:
                    scale_leaf = pow_Q[MAX_DEC - (tot_dec + k)]
                    for idx, no, mult in SUBSETS[k]:
                        if no == 0:
                            continue
                        bw = wt_num * mult * scale_leaf
                        if no == 1:
                            lm = canon_win_mask(dec_after_rest, undec[idx[0]])
                            if lm not in seen:
                                seen.add(lm)
                                queue.append(lm)
                            row[lm] += bw
                        else:
                            cur_d = dec_after_rest
                            for j in idx:
                                v = undec[j]
                                lm = canon_win_mask(cur_d, v)
                                if lm not in seen:
                                    seen.add(lm)
                                    queue.append(lm)
                                row[lm] += bw
                                cur_d |= NBR_BITS[v]

        dfs((ORIGIN,), init_dec, 0, 1, 0)
        rows_int[cm] = row

    states = sorted(rows_int.keys())
    s_idx = {s: i for i, s in enumerate(states)}
    N = len(states)
    M_int = [[0] * N for _ in range(N)]
    for i, s in enumerate(states):
        for lm, val in rows_int[s].items():
            M_int[i][s_idx[lm]] = val

    # Stage 1 (untrusted discovery): power iteration in float to find Perron eigenvector
    M_flt = [[val / DENOM for val in row] for row in M_int]
    v = [1.0] * N
    for _ in range(80):
        nv = [sum(M_flt[i][j] * v[j] for j in range(N)) for i in range(N)]
        mx = max(nv)
        v = [x / mx for x in nv]

    # Stage 2 (exact integer Collatz-Wielandt certification): M_int * v_int < DENOM * v_int
    SCALE = 10**9
    v_int = [max(1, int(round(x * SCALE))) for x in v]
    max_ratio = 0.0
    for i in range(N):
        lhs = sum(M_int[i][j] * v_int[j] for j in range(N))
        rhs = DENOM * v_int[i]
        assert lhs < rhs, f"Collatz-Wielandt failed at state {i}: {lhs/rhs:.10f} >= 1"
        r = lhs / rhs
        if r > max_ratio:
            max_ratio = r

    print(
        f"Certified Z^3 site percolation p >= {P}/{Q} ({P/Q:.6f}): "
        f"{N} states, exact max(Mv/v) = {max_ratio:.8f} < 1",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [f"{P}/{Q}", "1/2"]}))


if __name__ == "__main__":
    main()
