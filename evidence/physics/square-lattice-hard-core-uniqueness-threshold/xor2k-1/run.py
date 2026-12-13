#!/usr/bin/env python3
"""
Exact zero-float Collatz-Wielandt certificate for the upper bound
    lambda_u <= 5238/1000 = 5.238
on the uniqueness threshold of the hard-core model on Z^2.

Method:
1. By our Jordan Curve exclusion of degree-4 dual vertices (see README.md),
   every Peierls outer contour gamma(I) in the Blanca-Chen-Galvin-Randall-Tetali
   (2019) construction is a single simple (vertex-self-avoiding) closed cycle in
   the dual lattice (Z^2)* of length 4*l >= 8*m + 4 whose directed steps strictly
   alternate between horizontal (E/W from even dual vertices) and vertical
   (N/S from odd dual vertices).
2. Unfolding gamma* from a crossing of the nonnegative x-axis yields a
   (4*l - 1)-step alternating vertex-self-avoiding walk (all 4*l vertices distinct).
3. For memory K = 35 (forbidding all loops of length <= 36), we enumerate from
   scratch (zero embedded data) all N = 5,914,635 L/R-canonicalized K-step
   alternating SAWs and their exact transition graph A (out-degree <= 2,
   preserving multiplicity if both turns map to the same canonical state).
4. After untrusted float32 power iteration to approximate the Perron vector,
   we quantize to a strictly positive integer vector v in Z_{>0}^N and perform
   monotone exact-integer repair followed by an independent overflow-checked
   exact int64 verification of
       Q * (A v)_s <= P * v_s   for all s in {0, ..., N - 1},
   with P = 15,803,717 and Q = 10,000,000 (mu = P/Q = 1.5803717).
5. By exact Fraction arithmetic, (P/Q)^4 - 1 <= 5238/1000, proving
   lambda_u <= 5238/1000. Combined with Sinclair-Srivastava-Stefankovic-Yin
   (2017) lower bound lambda_u >= 2538/1000, we certify [2538/1000, 5238/1000].
"""

from array import array
from fractions import Fraction
import gc
import json
import sys
import numpy as np

DX = (1, 0, -1, 0)
DY = (0, 1, 0, -1)


def build_automaton(K: int):
    """Build the L/R-symmetric memory-K alternating SAW transition graph from scratch."""
    assert K >= 3 and K <= 50
    mask_all = (1 << (K - 1)) - 1
    msb = 1 << (K - 2)

    # Grid 64x64 centered at (32, 32). Since steps strictly alternate H/V,
    # a K-step walk plus 1 lookahead step moves at most ceil((K+1)/2) <= 18
    # units in x or y from (32, 32), staying strictly within [14, 50]^2.
    OX, OY = 32, 32
    max_reach = (K + 2) // 2
    assert OX - max_reach >= 1 and OX + max_reach <= 62

    vis = bytearray(4096)
    vis[OX * 64 + OY] = 1
    vis[(OX + 1) * 64 + OY] = 1
    vis[(OX + 1) * 64 + (OY + 1)] = 1

    codes = array("q")
    raw_n0 = array("q")
    raw_n1 = array("q")

    def dfs(x: int, y: int, d: int, step: int, code: int) -> None:
        if step == K:
            codes.append(code)

            # Turn L (bit 0)
            ld = (d + 1) & 3
            lx, ly = x + DX[ld], y + DY[ld]
            if not vis[lx * 64 + ly]:
                nc = ((code << 1) | 0) & mask_all
                if nc & msb:
                    nc ^= mask_all
                raw_n0.append(nc)
            else:
                raw_n0.append(-1)

            # Turn R (bit 1)
            rd = (d + 3) & 3
            rx, ry = x + DX[rd], y + DY[rd]
            if not vis[rx * 64 + ry]:
                nc = ((code << 1) | 1) & mask_all
                if nc & msb:
                    nc ^= mask_all
                raw_n1.append(nc)
            else:
                raw_n1.append(-1)
            return

        # L turn (0) before R turn (1) guarantees codes are generated in strictly increasing order
        ld = (d + 1) & 3
        lx, ly = x + DX[ld], y + DY[ld]
        li = lx * 64 + ly
        if not vis[li]:
            vis[li] = 1
            dfs(lx, ly, ld, step + 1, code << 1)
            vis[li] = 0

        rd = (d + 3) & 3
        rx, ry = x + DX[rd], y + DY[rd]
        ri = rx * 64 + ry
        if not vis[ri]:
            vis[ri] = 1
            dfs(rx, ry, rd, step + 1, (code << 1) | 1)
            vis[ri] = 0

    # Start with step 1 East (0,0)->(1,0) and step 2 North (first turn L = 0)
    dfs(OX + 1, OY + 1, 1, 2, 0)

    N = len(codes)
    codes_arr = np.frombuffer(codes, dtype=np.int64)
    assert N > 0 and bool(np.all(codes_arr[1:] > codes_arr[:-1])), "DFS codes must be strictly sorted"

    r0 = np.frombuffer(raw_n0, dtype=np.int64)
    m0 = r0 >= 0
    nxt0 = np.full(N, -1, dtype=np.int32)
    idx0 = np.searchsorted(codes_arr, r0[m0])
    assert bool(np.all(codes_arr[idx0] == r0[m0])), "Transition L lookup mismatch"
    nxt0[m0] = idx0.astype(np.int32)
    del r0, raw_n0, idx0

    r1 = np.frombuffer(raw_n1, dtype=np.int64)
    m1 = r1 >= 0
    nxt1 = np.full(N, -1, dtype=np.int32)
    idx1 = np.searchsorted(codes_arr, r1[m1])
    assert bool(np.all(codes_arr[idx1] == r1[m1])), "Transition R lookup mismatch"
    nxt1[m1] = idx1.astype(np.int32)
    del r1, raw_n1, idx1, codes_arr, codes
    gc.collect()

    return N, nxt0, nxt1, m0, m1


def main() -> None:
    K = 35
    P = 15_803_717
    Q = 10_000_000

    lam_lower = Fraction(2538, 1000)
    lam_upper = Fraction(5238, 1000)

    # Exact rational verification of (P/Q)^4 - 1 <= lam_upper
    mu_rat = Fraction(P, Q)
    assert (mu_rat ** 4) - 1 <= lam_upper, "Rational bound check failed"

    # Build exact K=35 automaton from scratch
    N, nxt0, nxt1, m0, m1 = build_automaton(K)
    print(f"Built K={K} automaton: N={N:,} canonical states", file=sys.stderr, flush=True)

    # Stage 1 (untrusted discovery): float32 power iteration
    t0_idx = nxt0[m0]
    t1_idx = nxt1[m1]
    v = np.ones(N, dtype=np.float32)
    for _ in range(200):
        nv = np.zeros(N, dtype=np.float32)
        nv[m0] += v[t0_idx]
        nv[m1] += v[t1_idx]
        mx = float(np.max(nv))
        v = nv / np.float32(mx)
    del t0_idx, t1_idx, m0, m1

    # Quantize to strictly positive int32 vector v_int >= 1
    SCALE = 10**8
    v_int = np.maximum(np.rint(v * SCALE).astype(np.int64), 1)
    assert int(v_int.max()) < (1 << 30)
    v_int = v_int.astype(np.int32)
    del v
    gc.collect()

    # Stage 2 (exact zero-float int64 certification with monotone integer repair)
    CHUNK = 500_000
    i64_lim = (1 << 63) - 1
    converged = False
    for rep in range(1, 61):
        nbad = 0
        for s0 in range(0, N, CHUNK):
            s1 = min(N, s0 + CHUNK)
            n0 = nxt0[s0:s1]
            n1 = nxt1[s0:s1]
            acc = np.zeros(s1 - s0, dtype=np.int64)
            mm0 = n0 >= 0
            acc[mm0] += v_int[n0[mm0]]
            mm1 = n1 >= 0
            acc[mm1] += v_int[n1[mm1]]
            lhs = acc * Q
            rhs = v_int[s0:s1].astype(np.int64) * P
            bad = lhs > rhs
            cnt = int(np.count_nonzero(bad))
            if cnt:
                nbad += cnt
                new_v = (lhs[bad] + (P - 1)) // P
                assert int(new_v.max()) < (1 << 30), "int32 overflow during monotone repair"
                v_int[s0:s1][bad] = new_v.astype(np.int32)
        print(f"exact int64 repair pass {rep}: n_bad={nbad}", file=sys.stderr, flush=True)
        if nbad == 0:
            converged = True
            break

    assert converged, "Monotone exact-integer Collatz-Wielandt repair did not converge"

    # Stage 3 (independent final exact int64 audit of all N states)
    v_min = int(v_int.min())
    v_max = int(v_int.max())
    assert v_min >= 1, "Certificate vector must be strictly positive on every state"
    assert v_max <= i64_lim // (2 * Q), "int64 overflow risk in LHS"
    assert v_max <= i64_lim // P, "int64 overflow risk in RHS"

    fail = 0
    for s0 in range(0, N, CHUNK):
        s1 = min(N, s0 + CHUNK)
        n0 = nxt0[s0:s1]
        n1 = nxt1[s0:s1]
        acc = np.zeros(s1 - s0, dtype=np.int64)
        mm0 = n0 >= 0
        acc[mm0] += v_int[n0[mm0]]
        mm1 = n1 >= 0
        acc[mm1] += v_int[n1[mm1]]
        fail += int(np.count_nonzero(acc * Q > v_int[s0:s1].astype(np.int64) * P))
    assert fail == 0, f"Exact Collatz-Wielandt audit failed on {fail} states"

    print(
        json.dumps(
            {
                "interval": [
                    f"{lam_lower.numerator}/{lam_lower.denominator}",
                    f"{lam_upper.numerator}/{lam_upper.denominator}",
                ]
            }
        )
    )


if __name__ == "__main__":
    main()
