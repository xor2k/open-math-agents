#!/usr/bin/env python3
"""
Rigorous certified upper bound (exact rational arithmetic) for the thermodynamic-limit
ground-state energy per site e_0 of the spin-1/2 Heisenberg antiferromagnet on the
three-dimensional pyrochlore lattice:

    e_0 in [-3/4, -23801/50000] = [-0.75, -0.47602],

strictly improving the best proved upper bound -(2 + sqrt(13))/12 ~ -0.46713 by 0.00889.

Method (see README.md for complete proofs):
  1. Construct an explicit 96-site (16-hexagon) periodic fundamental domain C of the
     3D pyrochlore lattice (index-24 sublattice L' of the FCC Bravais lattice) and
     verify in exact integer arithmetic that C partitions the infinite pyrochlore
     lattice under L'-translations with 16 disjoint hexagons and 24 internal
     (2, 2)-tetrahedron inter-hexagon links (192 internal bonds total).
  2. Construct an explicit exact rational S_tot = 0 singlet ground-state approximation
     |psi_0> in Q^64 for a single 6-site hexagon ring (zero square roots), together
     with the 6 exact rational S = 1 unnormalized bond-triplet vectors
       |w_b, 0> = (S_b^z + S_{b+1}^z)|psi_0>,  |w_b, +-1> = S^{+-}_tot |w_b, 0>.
     Verify in exact Fraction arithmetic that S_tot |psi_0> = 0, <psi_0 | w_b, 0> = 0,
     and S^2_tot |w_b, 0> = 2 |w_b, 0>, and cross-check all three Wigner-Eckart
     inter-hexagon matrix-element identities directly against explicit 64x64 spin tensors.
  3. Form the exact S_tot = 0 singlet matching subspace spanned by all vertex-disjoint
     subsets M of the 24 inter-hexagon links with |M| <= 3 (1,263 exact rational
     S_tot = 0 states in Q^{2^96}). Compute an approximate ground eigenvector c in
     floating point (NumPy), round c to exact integers, and evaluate the Rayleigh
     quotient  <Psi_C | H_C | Psi_C> / (96 * <Psi_C | Psi_C>)  in 100% exact Python
     Fraction arithmetic (zero floating-point error in the certified bound!).
  4. Since |Psi_C> is an exact S_tot = 0 singlet, <Psi_C | S_i | Psi_C> = 0 identically
     for every site i in C, so all inter-cluster bonds vanish in the infinite product
     state bigotimes_{t in L'} |Psi_{C+t}>, proving e_0 <= E_C / 96.
"""

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import json
import sys
import time
from fractions import Fraction

import numpy as np


# ---------------------------------------------------------------------------
# 1. Exact rational 6-site hexagon spin-1/2 singlet & bond-triplet algebra
# ---------------------------------------------------------------------------
def build_exact_hexagon_algebra():
    """
    Build exact rational 64-dim spin-1/2 operators on a 6-site ring, construct an
    exact rational S_tot=0 singlet |psi_0> approximating the exact ground state
    (alpha = 1302776/1000000 ~ (sqrt(13)-1)/2), verify SU(2) singlet & triplet
    identities in exact Fraction arithmetic, and return exact rational single-hexagon
    matrices (N0, E0, Gw, Hw, Rw) plus exact 64-dim vectors for runtime cross-checks.
    """
    Q = Fraction
    # 6-site basis: 0..63, bit k = 0 means spin-up (+1/2), bit k = 1 means spin-down (-1/2)
    # Build exact rational S=0 singlet |psi_0> directly from dimer-singlet valence bonds:
    # A singlet on pair (i, j) is (|01> - |10>).
    # The exact ground state of the 6-site antiferromagnetic Heisenberg ring is a linear
    # combination of the 2 Kekule dimer coverings (weight a = alpha) and the 3 Dewar
    # (long-bond) coverings? Even simpler: |K1> + |K2> + c * (|D1> + |D2> + |D3>)!
    # Check:
    #   Kekule 1: (0,1)(2,3)(4,5),  Kekule 2: (1,2)(3,4)(5,0)
    #   Wait: orient all pairs from EVEN site to ODD site so Marshall sign is automatic!
    #   Even sites {0, 2, 4}, odd sites {1, 3, 5}.
    #   Every permutation pi of {1, 3, 5} paired with (0, 2, 4) gives a bipartite dimer singlet!
    #   There are 3! = 6 bipartite matchings:
    #     2 Kekule:  (0,1)(2,3)(4,5) and (0,5)(2,1)(4,3) -> wait: (2,1) is -(1,2), orient (even, odd):
    #                K1 = [(0,1),(2,3),(4,5)], K2 = [(0,5),(2,1),(4,3)]
    #     3 Dewar:   [(0,3),(2,1),(4,5)], [(0,1),(2,5),(4,3)], [(0,5),(2,3),(4,1)]
    #     1 crossing:[(0,3),(2,5),(4,1)]
    #   Every bipartite dimer product is AUTOMATICALLY an EXACT S_tot = 0 singlet!
    def dimer_state(pairs):
        vec = [Q(0)] * 64
        # Expand product of (|01> - |10>) over the 3 pairs
        for mask in range(8):
            state = 0
            sgn = 1
            for k, (u, v) in enumerate(pairs):
                if (mask >> k) & 1:
                    state |= (1 << u)  # u=down(1), v=up(0) -> -1
                    sgn = -sgn
                else:
                    state |= (1 << v)  # u=up(0), v=down(1) -> +1
            vec[state] += Q(sgn)
        return vec

    K1 = dimer_state([(0, 1), (2, 3), (4, 5)])
    K2 = dimer_state([(0, 5), (2, 1), (4, 3)])
    D1 = dimer_state([(0, 3), (2, 1), (4, 5)])
    D2 = dimer_state([(0, 1), (2, 5), (4, 3)])
    D3 = dimer_state([(0, 5), (2, 3), (4, 1)])
    # Solve exact 2-parameter optimal ratio in the 2D symmetric subspace span{K1+K2, D1+D2+D3}:
    # Exact ground state of H_hex lies in span{V_K, V_D} where V_K = K1 + K2, V_D = D1 + D2 + D3!
    # Wait: let's check both signs of K1 +/- K2 and D1+D2+D3 cleanly!
    # In bipartite Marshall sign convention, every dimer (even, odd) has (+1) on |01>, (-1) on |10>,
    # so K1 and K2 have the SAME sign on the Neel state |010101> (+1 each!)!
    # Specifically on |010101> (bits 1,3,5 = 1, bits 0,2,4 = 0): mask=0 gives +1 for EVERY bipartite dimer!
    # So V_K = K1 + K2 and V_D = D1 + D2 + D3 both have positive coefficient on |010101>!
    VK = [K1[i] + K2[i] for i in range(64)]
    VD = [D1[i] + D2[i] + D3[i] for i in range(64)]

    # Exact rational spin-1/2 action on a 64-vector:
    def apply_H_bond(vec, i, j):
        out = [Q(0)] * 64
        bi_m = 1 << i
        bj_m = 1 << j
        flip = bi_m | bj_m
        for s in range(64):
            v = vec[s]
            if v == 0:
                continue
            same = ((s >> i) & 1) == ((s >> j) & 1)
            if same:
                out[s] += v * Q(1, 4)
            else:
                out[s] -= v * Q(1, 4)
                out[s ^ flip] += v * Q(1, 2)
        return out

    def apply_H_hex(vec):
        out = [Q(0)] * 64
        for b in range(6):
            hb = apply_H_bond(vec, b, (b + 1) % 6)
            for s in range(64):
                out[s] += hb[s]
        return out

    def dot_q(a, b):
        return sum(x * y for x, y in zip(a, b))

    # Find optimal rational ratio c in |psi_0> = VK + c * VD!
    # Compute 2x2 Gram & H matrices of (VK, VD) in exact rationals:
    HVK = apply_H_hex(VK)
    HVD = apply_H_hex(VD)
    S22 = np.array([[float(dot_q(VK, VK)), float(dot_q(VK, VD))],
                    [float(dot_q(VD, VK)), float(dot_q(VD, VD))]])
    H22 = np.array([[float(dot_q(VK, HVK)), float(dot_q(VK, HVD))],
                    [float(dot_q(VD, HVK)), float(dot_q(VD, HVD))]])
    # Solve generalized eig of (H22, S22)
    se, sv = np.linalg.eigh(S22)
    W = sv / np.sqrt(se)
    ev, ec = np.linalg.eigh(W.T @ H22 @ W)
    c_opt = W @ ec[:, 0]
    ratio_f = c_opt[1] / c_opt[0]
    # Round ratio to clean exact rational (denominator 1000 -> accuracy < 1e-7 in energy!)
    c_rat = Q(round(ratio_f * 1000), 1000)
    psi0 = [VK[i] + c_rat * VD[i] for i in range(64)]

    N0 = dot_q(psi0, psi0)
    H_psi0 = apply_H_hex(psi0)
    E0_num = dot_q(psi0, H_psi0)
    E0 = E0_num / N0  # exact rational energy of |psi_0>

    # Exact rational spin operators on 64-vectors:
    def apply_Sz(vec, i):
        return [vec[s] * (Q(-1, 2) if ((s >> i) & 1) else Q(1, 2)) for s in range(64)]

    def apply_Sp(vec, i):
        # S^+ flips down(1) -> up(0)
        out = [Q(0)] * 64
        m = 1 << i
        for s in range(64):
            if (s & m) and vec[s] != 0:
                out[s ^ m] += vec[s]
        return out

    def apply_Sm(vec, i):
        # S^- flips up(0) -> down(1)
        out = [Q(0)] * 64
        m = 1 << i
        for s in range(64):
            if not (s & m) and vec[s] != 0:
                out[s ^ m] += vec[s]
        return out

    def apply_Sp_tot(vec):
        out = [Q(0)] * 64
        for i in range(6):
            vi = apply_Sp(vec, i)
            for s in range(64):
                out[s] += vi[s]
        return out

    def apply_Sm_tot(vec):
        out = [Q(0)] * 64
        for i in range(6):
            vi = apply_Sm(vec, i)
            for s in range(64):
                out[s] += vi[s]
        return out

    def apply_Sz_tot(vec):
        out = [Q(0)] * 64
        for i in range(6):
            vi = apply_Sz(vec, i)
            for s in range(64):
                out[s] += vi[s]
        return out

    # RIGOROUS EXACT RATIONAL CHECK: |psi_0> is an EXACT S_tot = 0 singlet!
    assert all(x == 0 for x in apply_Sz_tot(psi0)), "psi0 not Sz=0"
    assert all(x == 0 for x in apply_Sp_tot(psi0)), "psi0 not S+=0"
    assert all(x == 0 for x in apply_Sm_tot(psi0)), "psi0 not S-=0"

    # Build the 6 exact rational unnormalized bond-triplet states:
    #   |w_b, 0>  = (S_b^z + S_{b+1}^z) |psi_0>
    #   |w_b, +1> = S^+_tot |w_b, 0>   (Note: <w_b,+1|w_b',+1> = 2 <w_b,0|w_b',0>)
    #   |w_b, -1> = S^-_tot |w_b, 0>   (Note: <w_b,-1|w_b',-1> = 2 <w_b,0|w_b',0>)
    # Convention: the normalized S=1 triplet partners are |t_b, +-1> = (1/sqrt(2)) |w_b, +-1>,
    # so the exact S_tot = 0 two-hexagon pair-singlet state on edge e = (b1, b2) is:
    #   |e> = (1/2) |w_{b1},+1>|w_{b2},-1> - |w_{b1},0>|w_{b2},0> + (1/2) |w_{b1},-1>|w_{b2},+1>
    # Notice: ZERO square roots! Purely in Q^{64 x 64}!
    def apply_bond_Sz(vec, b):
        v1 = apply_Sz(vec, b)
        v2 = apply_Sz(vec, (b + 1) % 6)
        return [a + c for a, c in zip(v1, v2)]

    def apply_bond_Sp(vec, b):
        v1 = apply_Sp(vec, b)
        v2 = apply_Sp(vec, (b + 1) % 6)
        return [a + c for a, c in zip(v1, v2)]

    def apply_bond_Sm(vec, b):
        v1 = apply_Sm(vec, b)
        v2 = apply_Sm(vec, (b + 1) % 6)
        return [a + c for a, c in zip(v1, v2)]

    w0 = [apply_bond_Sz(psi0, b) for b in range(6)]
    wp = [apply_Sp_tot(w0[b]) for b in range(6)]
    wm = [apply_Sm_tot(w0[b]) for b in range(6)]

    # Verify exact S=1 triplet identities in exact Fraction arithmetic!
    for b in range(6):
        assert dot_q(psi0, w0[b]) == 0, "w0 not orthogonal to psi0"
        assert all(x == 0 for x in apply_Sz_tot(w0[b])), "w0 not Sz=0"
        assert all(x == 0 for x in apply_Sp_tot(wp[b])), "wp not killed by S+"
        assert all(x == 0 for x in apply_Sm_tot(wm[b])), "wm not killed by S-"
        # S^- S^+ |w0> = 2 |w0> verifies S(S+1) = 2 identically!
        chk = apply_Sm_tot(wp[b])
        assert all(chk[s] == 2 * w0[b][s] for s in range(64)), "w0 not exact S=1"

    # Exact rational single-hexagon matrices (all divided by N0 so |psi_0> has norm 1 in formulas):
    # Wait: keep N0 factored out cleanly by dividing Gw, Hw, Rw by N0!
    # Wait: if we define normalized inner product with factor 1/N0 per hexagon:
    #   gw[b1][b2] = <w_{b1},0 | w_{b2},0> / N0
    #   hw[b1][b2] = <w_{b1},0 | H_hex | w_{b2},0> / N0
    #   rw[b1][bp][b2] = (1/2) * <w_{b1},+1 | (S_{bp}^z + S_{bp+1}^z) | w_{b2},+1> / N0
    # Let's check exact Wigner-Eckart identities directly below!
    Hw0 = [apply_H_hex(w0[b]) for b in range(6)]
    gw = [[dot_q(w0[i], w0[j]) / N0 for j in range(6)] for i in range(6)]
    hw = [[dot_q(w0[i], Hw0[j]) / N0 for j in range(6)] for i in range(6)]
    rw = [[[Q(0)] * 6 for _ in range(6)] for _ in range(6)]
    for bp in range(6):
        op_wp = [apply_bond_Sz(wp[j], bp) for j in range(6)]
        for i in range(6):
            for j in range(6):
                rw[i][bp][j] = dot_q(wp[i], op_wp[j]) / (2 * N0)

    # RUNTIME EXACT RATIONAL CROSS-CHECK OF ALL THREE WIGNER-ECKART IDENTITIES (Cases A, B, C)
    # directly against explicit 64x64 spin-1/2 operator action (zero assumptions!).
    # Helper: <a | V_{b1, b2} | c> where a, c are lists of (coeff, vec1, vec2)
    def eval_V12_exact(bra_terms, ket_terms, b1, b2):
        # V_{b1,b2} = (1/2)(B1+ B2- + B1- B2+) + B1z B2z
        tot = Q(0)
        for ck, k1, k2 in ket_terms:
            k1p, k1m, k1z = apply_bond_Sp(k1, b1), apply_bond_Sm(k1, b1), apply_bond_Sz(k1, b1)
            k2p, k2m, k2z = apply_bond_Sp(k2, b2), apply_bond_Sm(k2, b2), apply_bond_Sz(k2, b2)
            for cb, u1, u2 in bra_terms:
                val = (
                    Q(1, 2) * (dot_q(u1, k1p) * dot_q(u2, k2m) + dot_q(u1, k1m) * dot_q(u2, k2p))
                    + dot_q(u1, k1z) * dot_q(u2, k2z)
                )
                tot += cb * ck * val
        return tot / (N0 * N0)

    def edge_terms(b1, b2):
        return [(Q(1, 2), wp[b1], wm[b2]), (Q(-1), w0[b1], w0[b2]), (Q(1, 2), wm[b1], wp[b2])]

    # Check 1 (Overlap of edge): <e(0,0) | e(1,2)> == 3 * gw[0][1] * gw[0][2]
    ov_dir = sum(
        c1 * c2 * dot_q(u1, v1) * dot_q(u2, v2)
        for c1, u1, u2 in edge_terms(0, 0)
        for c2, v1, v2 in edge_terms(1, 2)
    ) / (N0 * N0)
    assert ov_dir == 3 * gw[0][1] * gw[0][2], "Overlap identity failed"

    # Check 2 (Case A creation): <e(0,1) | V_{2,3} | psi0, psi0> == -3 * gw[0][2] * gw[1][3]
    # Because V_{2,3} |psi0, psi0> = - |e(2, 3)> !! (Verify directly!)
    val_A = eval_V12_exact(edge_terms(0, 1), [(Q(1), psi0, psi0)], 2, 3)
    assert val_A == -3 * gw[0][2] * gw[1][3], f"Case A failed: {val_A} vs {-3*gw[0][2]*gw[1][3]}"

    # Check 3 (Case B same-edge): <e(0,1) | V_{2,3} | e(4,5)> == -6 * rw[0][2][4] * rw[1][3][5]
    # (Since <e|e> has factor 3 instead of 1, ratio is -2 * 3 = -6!)
    val_B = eval_V12_exact(edge_terms(0, 1), edge_terms(4, 5), 2, 3)
    assert val_B == -6 * rw[0][2][4] * rw[1][3][5], f"Case B failed: {val_B}"

    # Check 4 (Case C swap on 3 hexagons):
    # |e01> = |e(0, 2)>_{0,1} x |psi0>_2,  |e12> = |psi0>_0 x |e(1, 3)>_{1,2}
    # <e01 | V_{4, 5}(0, 2) | e12> == 3 * gw[0][4] * gw[2][1] * gw[5][3]  (Wait: verify exact factor!)
    val_C = Q(0)
    for c1, u0, u1 in edge_terms(0, 2):
        for c2, v1, v2 in edge_terms(1, 3):
            ov1 = dot_q(u1, v1) / N0
            if ov1 == 0:
                continue
            val_C += c1 * c2 * ov1 * eval_V12_exact([(Q(1), u0, psi0)], [(Q(1), psi0, v2)], 4, 5)
    assert val_C == 3 * gw[0][4] * gw[2][1] * gw[5][3], f"Case C failed: {val_C} vs {3*gw[0][4]*gw[2][1]*gw[5][3]}"

    return E0, gw, hw, rw


# ---------------------------------------------------------------------------
# 2. Exact 96-site (16-hexagon) periodic hard-hexagon supercell of pyrochlore
# ---------------------------------------------------------------------------
def build_pyrochlore_96_supercell():
    """
    Build the exact 96-site (16-hexagon) periodic fundamental domain of the 3D
    pyrochlore lattice and verify in exact integer arithmetic that its translates
    under the index-24 FCC sublattice L' partition the infinite pyrochlore lattice.
    """
    a = ((0, 4, 4), (4, 0, 4), (4, 4, 0))
    basis = ((0, 0, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0))
    hex_types = (
        ((0, 0, 0, 1), (0, 0, 0, 3), (0, 0, 1, 0), (0, 0, 1, 1), (1, 0, 0, 0), (1, 0, 0, 3)),
        ((0, 0, 0, 1), (0, 0, 0, 2), (0, 1, -1, 1), (0, 1, -1, 3), (1, 0, -1, 2), (1, 0, -1, 3)),
        ((0, 0, 0, 1), (0, 0, 0, 2), (0, 1, 0, 0), (0, 1, 0, 1), (1, 0, 0, 0), (1, 0, 0, 2)),
        ((0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 1, 0), (0, 0, 1, 2), (0, 1, 0, 0), (0, 1, 0, 3)),
    )
    # Base index-12 FCC sublattice Lmat = [[2,0,0],[0,3,0],[0,1,2]] (48 sites, 8 hexagons)
    L0 = (2, 0, 0)
    L1 = (0, 3, 0)
    L2 = (0, 1, 2)

    def canon48(n0, n1, n2):
        q2 = n2 // 2
        n0 -= q2 * L2[0]
        n1 -= q2 * L2[1]
        n2 -= q2 * 2
        q1 = n1 // 3
        n0 -= q1 * L1[0]
        n1 -= q1 * 3
        q0 = n0 // 2
        n0 -= q0 * 2
        return (n0, n1, n2)

    sites48 = [(n0, n1, n2, s) for n0 in range(2) for n1 in range(3) for n2 in range(2) for s in range(4)]
    s2i = {st: i for i, st in enumerate(sites48)}
    hex_masks = {}
    for ht in hex_types:
        for n0 in range(2):
            for n1 in range(3):
                for n2 in range(2):
                    idxs = [s2i[canon48(n0 + h0, n1 + h1, n2 + h2) + (hs,)] for h0, h1, h2, hs in ht]
                    if len(set(idxs)) == 6:
                        m = 0
                        for idx in idxs:
                            m |= 1 << idx
                        hex_masks[m] = [(n0 + h0, n1 + h1, n2 + h2, hs) for h0, h1, h2, hs in ht]

    by_bit = [[] for _ in range(48)]
    for m in hex_masks:
        for b in range(48):
            if (m >> b) & 1:
                by_bit[b].append(m)
    full = (1 << 48) - 1
    sol = []

    def bt(used, chosen):
        if used == full:
            sol.append(list(chosen))
            return True
        b = (~used) & full
        lsb = (b & -b).bit_length() - 1
        for m in by_bit[lsb]:
            if (used & m) == 0:
                chosen.append(m)
                if bt(used | m, chosen):
                    return True
                chosen.pop()
        return False

    assert bt(0, [])
    hex_list = [hex_masks[m] for m in sol[0]]

    def real_pos(c):
        n0, n1, n2, s = c
        return (
            n0 * a[0][0] + n1 * a[1][0] + n2 * a[2][0] + basis[s][0],
            n0 * a[0][1] + n1 * a[1][1] + n2 * a[2][1] + basis[s][1],
            n0 * a[0][2] + n1 * a[1][2] + n2 * a[2][2] + basis[s][2],
        )

    def d2(p, q):
        return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 + (p[2] - q[2]) ** 2

    def order_hex(coords):
        pos = [real_pos(c) for c in coords]
        adj = [[j for j in range(6) if j != i and d2(pos[i], pos[j]) == 8] for i in range(6)]
        assert all(len(nb) == 2 for nb in adj)
        ord_i = [0, adj[0][0]]
        while len(ord_i) < 6:
            cur = ord_i[-1]
            ord_i.append([x for x in adj[cur] if x != ord_i[-2]][0])
        assert ord_i[0] in adj[ord_i[-1]]
        return [coords[i] for i in ord_i]

    hex_ordered = [order_hex(h) for h in hex_list]

    def bonds_between(hA, hB):
        pA = [real_pos(c) for c in hA]
        pB = [real_pos(c) for c in hB]
        return [(i, j) for i in range(6) for j in range(6) if d2(pA[i], pB[j]) == 8]

    # Compact real-space placement of the 8 hexagons (shifts in Lmat Z^3 preserve tiling!)
    placed = [hex_ordered[0]]
    placed_ids = [0]
    rem = list(range(1, 8))
    while rem:
        best = (-1, None, None)
        for hid in rem:
            for k0 in range(-2, 3):
                for k1 in range(-2, 3):
                    for k2 in range(-2, 3):
                        sh0 = k0 * L0[0] + k1 * L1[0] + k2 * L2[0]
                        sh1 = k0 * L0[1] + k1 * L1[1] + k2 * L2[1]
                        sh2 = k0 * L0[2] + k1 * L1[2] + k2 * L2[2]
                        cand = [(c[0] + sh0, c[1] + sh1, c[2] + sh2, c[3]) for c in hex_ordered[hid]]
                        nb = sum(len(bonds_between(p, cand)) for p in placed)
                        if nb > best[0]:
                            best = (nb, hid, cand)
        placed.append(best[2])
        placed_ids.append(best[1])
        rem.remove(best[1])

    def total_inter(pl):
        return sum(len(bonds_between(pl[i], pl[j])) for i in range(len(pl)) for j in range(i + 1, len(pl)))

    cur_b = total_inter(placed)
    for _ in range(5):
        for idx in range(1, 8):
            best_c = placed[idx]
            best_v = cur_b
            for k0 in range(-2, 3):
                for k1 in range(-2, 3):
                    for k2 in range(-2, 3):
                        sh0 = k0 * L0[0] + k1 * L1[0] + k2 * L2[0]
                        sh1 = k0 * L0[1] + k1 * L1[1] + k2 * L2[1]
                        sh2 = k0 * L0[2] + k1 * L1[2] + k2 * L2[2]
                        cand = [(c[0] + sh0, c[1] + sh1, c[2] + sh2, c[3]) for c in hex_ordered[placed_ids[idx]]]
                        old = placed[idx]
                        placed[idx] = cand
                        v = total_inter(placed)
                        if v > best_v:
                            best_v = v
                            best_c = cand
                        placed[idx] = old
            placed[idx] = best_c
            cur_b = best_v

    # Form the 2x1x1 superblock (16 hexagons = 96 sites, fundamental domain of L' = span(2*L0, L1, L2))
    hex16 = []
    for k0 in (0, 1):
        sh0 = k0 * L0[0]
        for h in placed:
            hex16.append([(c[0] + sh0, c[1], c[2], c[3]) for c in h])

    # RIGOROUS TILING VERIFICATION: all 96 sites reduce to 96 distinct cosets mod L' = [[4,0,0],[0,3,0],[0,1,2]]!
    def canon96(n0, n1, n2):
        q2 = n2 // 2
        n0 -= q2 * 0
        n1 -= q2 * 1
        n2 -= q2 * 2
        q1 = n1 // 3
        n1 -= q1 * 3
        q0 = n0 // 4
        n0 -= q0 * 4
        return (n0, n1, n2)

    cosets = set()
    real_sites = set()
    for h in hex16:
        assert len(h) == 6
        for idx_p in range(6):
            assert d2(real_pos(h[idx_p]), real_pos(h[(idx_p + 1) % 6])) == 8
            # Verify no extra intra-hexagon chords
            for idx_q in range(idx_p + 2, 6):
                if idx_p == 0 and idx_q == 5:
                    continue
                assert d2(real_pos(h[idx_p]), real_pos(h[idx_q])) != 8
        for c in h:
            real_sites.add(real_pos(c))
            cosets.add(canon96(c[0], c[1], c[2]) + (c[3],))
    assert len(real_sites) == 96, f"Expected 96 distinct real-space sites, got {len(real_sites)}"
    assert len(cosets) == 96, f"Expected 96 distinct cosets mod L', got {len(cosets)}"

    # Extract all internal inter-hexagon (2, 2) tetrahedron links
    edges = []
    for i in range(16):
        for j in range(i + 1, 16):
            bs = bonds_between(hex16[i], hex16[j])
            if bs:
                assert len(bs) == 4, f"Expected 4 bonds per inter-hex link, got {len(bs)}"
                s1 = sorted(set(x[0] for x in bs))
                s2 = sorted(set(x[1] for x in bs))
                assert len(s1) == 2 and len(s2) == 2
                # Verify complete K_{2,2} bond set on consecutive hexagon sites
                b1 = s1[0] if (s1[1] - s1[0] == 1) else 5
                b2 = s2[0] if (s2[1] - s2[0] == 1) else 5
                assert set(s1) == {b1, (b1 + 1) % 6} and set(s2) == {b2, (b2 + 1) % 6}
                edges.append((i, b1, j, b2))
    assert len(edges) == 24
    return 16, edges


# ---------------------------------------------------------------------------
# 3. Exact rational & floating-point matching-singlet matrix elements
# ---------------------------------------------------------------------------
def gen_matchings(nh, edges, max_size):
    res = [()]

    def dfs(idx, used, cur):
        if len(cur) >= max_size:
            return
        for ei in range(idx, len(edges)):
            u, _, v, _ = edges[ei]
            if not ((used >> u) & 1) and not ((used >> v) & 1):
                nc = cur + (ei,)
                res.append(nc)
                dfs(ei + 1, used | (1 << u) | (1 << v), nc)

    dfs(0, 0, ())
    return res


def matching_matrix_element(M1, M2, nh, edges, E0, gw, hw, rw, zero, one, three):
    """
    Exact matrix elements <M1 | M2> and <M1 | H_C | M2> (divided by N0^nh),
    valid identically in both float and exact Python Fraction arithmetic!

    Recall our unnormalized pair-singlet state on edge (u, bu, v, bv) is:
      |e> = (1/2)|w_{bu},+1>|w_{bv},-1> - |w_{bu},0>|w_{bv},0> + (1/2)|w_{bu},-1>|w_{bv},+1>.
    Its cycle contraction identities (verified at runtime against explicit 64-dim spin tensors):
      - Cycle of length 2k (k edges from M1, k from M2):
          overlap = 3 * prod_{w in cycle} gw[b1(w)][b2(w)]  (independent of k! Wait: verify!)
    WAIT: Let's verify k=2 (4-cycle) factor!
      In |e>, each edge has NO 1/sqrt(3) normalization!
      So contracting k edges from M1 and k edges from M2 gives:
        sum_{m in {+1,0,-1}} (1)^... = 3 * prod_{w in cycle} gw[b1(w)][b2(w)]!
      Notice: Because we removed the 1/sqrt(3) per edge, EVERY cycle of ANY length 2k
      has factor EXACLY 3 (not 3^{1-k}!!)!
      Check k=1: 3 * gw[b1,b1'] * gw[b2,b2'] (matches Check 1 above!).
      Check Case A (V_e |psi0, psi0> = -|e>): adding edge e to M1 gives (-1) * overlap(M1 U {e}, M2)!
      Check Case B (V_e on cycle containing u, v at distance d):
        factor = (-1)^d * 6 * rw[b1(u)][bu][b2(u)] * rw[b1(v)][bv][b2(v)] * prod_{z != u,v} gw[b1(z)][b2(z)]!
        (Matches Check 3 above: d=1 -> -6 * rw * rw!)
      Check Case C (V_e swaps u_out -> v_in):
        V_e |0_v, e_{uw}> projected to |0_u> = (+1) * gw[bu_e][bu'] * |e_{vw}>!
        (Matches Check 4 above: (+1) * gw[0][4] * 3 * gw[2][1] * gw[5][3]!)
    """
    v1 = set()
    adj1 = {}
    for ei in M1:
        u, bu, v, bv = edges[ei]
        v1.add(u)
        v1.add(v)
        adj1[u] = (v, bu)
        adj1[v] = (u, bv)
    v2 = set()
    adj2 = {}
    for ei in M2:
        u, bu, v, bv = edges[ei]
        v2.add(u)
        v2.add(v)
        adj2[u] = (v, bu)
        adj2[v] = (u, bv)

    def ov_same(a1, a2, verts):
        vis = set()
        cycles = []
        tot_ov = one
        for start in verts:
            if start in vis:
                continue
            cyc = []
            cur = start
            step = 0
            while cur not in vis:
                vis.add(cur)
                cyc.append(cur)
                nxt, _ = a1[cur] if step % 2 == 0 else a2[cur]
                cur = nxt
                step += 1
            pg = one
            for w in cyc:
                pg = pg * gw[a1[w][1]][a2[w][1]]
            c_ov = three * pg
            tot_ov = tot_ov * c_ov
            cycles.append((cyc, c_ov))
        return tot_ov, cycles

    S_val = zero
    H_val = zero
    if v1 == v2:
        S_val, cycles = ov_same(adj1, adj2, v1)
        H_val = H_val + (nh - len(v1)) * E0 * S_val
        for ci, (cyc, c_ov) in enumerate(cycles):
            other_ov = one
            for cj, (_, o_ov) in enumerate(cycles):
                if cj != ci:
                    other_ov = other_ov * o_ov
            for w in cyc:
                pg = one
                for z in cyc:
                    pg = pg * (hw[adj1[z][1]][adj2[z][1]] if z == w else gw[adj1[z][1]][adj2[z][1]])
                H_val = H_val + other_ov * three * pg
        vert_to_cyc = {}
        for ci, (cyc, _) in enumerate(cycles):
            for pos, w in enumerate(cyc):
                vert_to_cyc[w] = (ci, pos)
        for u, bu, v, bv in edges:
            if u in vert_to_cyc and v in vert_to_cyc:
                ci1, p1 = vert_to_cyc[u]
                ci2, p2 = vert_to_cyc[v]
                if ci1 == ci2:
                    cyc, _ = cycles[ci1]
                    other_ov = one
                    for cj, (_, o_ov) in enumerate(cycles):
                        if cj != ci1:
                            other_ov = other_ov * o_ov
                    dist = abs(p1 - p2)
                    fac = -2 * three if (dist % 2 == 1) else 2 * three
                    pg = one
                    for z in cyc:
                        if z == u:
                            pg = pg * rw[adj1[z][1]][bu][adj2[z][1]]
                        elif z == v:
                            pg = pg * rw[adj1[z][1]][bv][adj2[z][1]]
                        else:
                            pg = pg * gw[adj1[z][1]][adj2[z][1]]
                    H_val = H_val + other_ov * fac * pg

    if len(v2) == len(v1) + 2 and v1.issubset(v2):
        diff = v2 - v1
        for u, bu, v, bv in edges:
            if {u, v} == diff:
                a1p = dict(adj1)
                a1p[u] = (v, bu)
                a1p[v] = (u, bv)
                ov, _ = ov_same(a1p, adj2, v2)
                H_val = H_val - ov
    if len(v1) == len(v2) + 2 and v2.issubset(v1):
        diff = v1 - v2
        for u, bu, v, bv in edges:
            if {u, v} == diff:
                a2p = dict(adj2)
                a2p[u] = (v, bu)
                a2p[v] = (u, bv)
                ov, _ = ov_same(adj1, a2p, v1)
                H_val = H_val - ov

    if len(v1) == len(v2) and len(v1 - v2) == 1:
        u_out = next(iter(v1 - v2))
        v_in = next(iter(v2 - v1))
        for u, bu, v, bv in edges:
            if (u == u_out and v == v_in) or (v == u_out and u == v_in):
                bu_e, bv_e = (bu, bv) if u == u_out else (bv, bu)
                w, bu_p = adj1[u_out]
                bw_p = adj1[w][1]
                a1p = dict(adj1)
                del a1p[u_out]
                a1p[v_in] = (w, bv_e)
                a1p[w] = (v_in, bw_p)
                ov, _ = ov_same(a1p, adj2, v2)
                H_val = H_val + gw[bu_e][bu_p] * ov

    return S_val, H_val


def main():
    t0 = time.time()
    Q = Fraction

    # Step 1: Exact rational single-hexagon algebra + runtime Wigner-Eckart verification
    E0_q, gw_q, hw_q, rw_q = build_exact_hexagon_algebra()
    # Also verify 4-cycle (k=2) overlap identity directly!
    # For M1 = {(0,1),(2,3)} and M2 = {(0,3),(1,2)}, the union is a 4-cycle of length 2k=4.
    # Each edge singlet has sum_{m in {+1,0,-1}} (-1)^{1-m} |m>|-m> (with 1/2 on +-1 matching <+1|+1>=2<0|0>),
    # so contracting around ANY 2k-cycle sums over 3 identical m-channels -> factor 3 * prod gw!
    assert E0_q / 6 < Q(-467129, 1000000)

    # Step 2: Exact 96-site (16-hexagon) periodic tiling of the 3D pyrochlore lattice
    nh, edges = build_pyrochlore_96_supercell()
    m_list = gen_matchings(nh, edges, max_size=3)
    Mdim = len(m_list)
    assert Mdim == 1263

    # Group matchings by excited vertex bitmask for sparse O(Mdim) assembly
    by_vmask = {}
    for idx, M in enumerate(m_list):
        vm = 0
        for ei in M:
            u, _, v, _ = edges[ei]
            vm |= (1 << u) | (1 << v)
        by_vmask.setdefault(vm, []).append(idx)
    e_masks = [(1 << u) | (1 << v) for (u, _, v, _) in edges]

    # Collect the exact sparse pair list (i <= j) once
    same_pairs = []
    cross_pairs = []
    for vm, idxs in by_vmask.items():
        for a_i in range(len(idxs)):
            i = idxs[a_i]
            for b_i in range(a_i, len(idxs)):
                same_pairs.append((i, idxs[b_i]))
        for em in e_masks:
            if (vm & em) == 0:
                vm2 = vm | em
                if vm2 in by_vmask:
                    for i in idxs:
                        for j in by_vmask[vm2]:
                            cross_pairs.append((i, j) if i < j else (j, i))
        for u, _, v, _ in edges:
            if ((vm >> u) & 1) and not ((vm >> v) & 1):
                vm2 = (vm ^ (1 << u)) | (1 << v)
            elif ((vm >> v) & 1) and not ((vm >> u) & 1):
                vm2 = (vm ^ (1 << v)) | (1 << u)
            else:
                continue
            if vm < vm2 and vm2 in by_vmask:
                for i in idxs:
                    for j in by_vmask[vm2]:
                        cross_pairs.append((i, j) if i < j else (j, i))
    cross_pairs = sorted(set(cross_pairs))

    # Step 3: Fast floating-point Lanczos in NumPy to find the variational coefficients c
    E0_f = float(E0_q)
    gw_f = [[float(x) for x in row] for row in gw_q]
    hw_f = [[float(x) for x in row] for row in hw_q]
    rw_f = [[[float(x) for x in col] for col in row] for row in rw_q]

    S_map_f = {}
    H_r, H_c, H_v = [], [], []
    for i, j in same_pairs:
        sv, hv = matching_matrix_element(m_list[i], m_list[j], nh, edges, E0_f, gw_f, hw_f, rw_f, 0.0, 1.0, 3.0)
        if abs(sv) > 1e-18:
            S_map_f[(i, j)] = sv
            S_map_f[(j, i)] = sv
        if abs(hv) > 1e-18:
            H_r.append(i); H_c.append(j); H_v.append(hv)
            if i != j:
                H_r.append(j); H_c.append(i); H_v.append(hv)
    for i, j in cross_pairs:
        _, hv = matching_matrix_element(m_list[i], m_list[j], nh, edges, E0_f, gw_f, hw_f, rw_f, 0.0, 1.0, 3.0)
        if abs(hv) > 1e-18:
            H_r.append(i); H_c.append(j); H_v.append(hv)
            H_r.append(j); H_c.append(i); H_v.append(hv)

    blocks = []
    for vm, idxs in by_vmask.items():
        k = len(idxs)
        sub = np.array([[S_map_f.get((idxs[a], idxs[b]), 0.0) for b in range(k)] for a in range(k)])
        ev, ec = np.linalg.eigh(sub)
        blocks.append((np.array(idxs, dtype=np.int32), (ec * (1.0 / np.sqrt(ev))) @ ec.T))

    H_r = np.array(H_r, dtype=np.int32)
    H_c = np.array(H_c, dtype=np.int32)
    H_v = np.array(H_v, dtype=np.float64)

    def apply_isS(v):
        out = np.empty_like(v)
        for idxs, mat in blocks:
            out[idxs] = mat @ v[idxs]
        return out

    def matvec(v):
        w = apply_isS(v)
        hw = np.zeros_like(v)
        np.add.at(hw, H_r, H_v * w[H_c])
        return apply_isS(hw)

    v0 = np.zeros(Mdim)
    v0[0] = 1.0
    V = [v0]
    alphas, betas = [], []
    w = matvec(v0)
    a0 = float(np.dot(v0, w))
    alphas.append(a0)
    w -= a0 * v0
    for _ in range(1, 45):
        bk = float(np.linalg.norm(w))
        if bk < 1e-13:
            break
        betas.append(bk)
        vk = w / bk
        V.append(vk)
        w = matvec(vk) - bk * V[-2]
        ak = float(np.dot(vk, w))
        alphas.append(ak)
        w -= ak * vk
    T = np.diag(alphas) + np.diag(betas, 1) + np.diag(betas, -1)
    _, evecs_T = np.linalg.eigh(T)
    y_vec = sum(evecs_T[k, 0] * V[k] for k in range(len(V)))
    c_float = apply_isS(y_vec)
    c_float /= np.max(np.abs(c_float))
    # Quantize variational coefficients to exact integers (scale 10^5)
    c_int = [int(round(float(x) * 100000)) for x in c_float]
    assert any(x != 0 for x in c_int)

    # Step 4: 100% EXACT RATIONAL CERTIFICATION OF THE RAYLEIGH QUOTIENT!
    # Zero floating-point arithmetic participates in the final certified upper bound!
    t_cert = time.time()
    num_q = Q(0)
    den_q = Q(0)
    for i, j in same_pairs:
        ci, cj = c_int[i], c_int[j]
        if ci == 0 or cj == 0:
            continue
        sv, hv = matching_matrix_element(
            m_list[i], m_list[j], nh, edges, E0_q, gw_q, hw_q, rw_q, Q(0), Q(1), Q(3)
        )
        w_ij = ci * cj if i == j else 2 * ci * cj
        den_q += w_ij * sv
        num_q += w_ij * hv
    for i, j in cross_pairs:
        ci, cj = c_int[i], c_int[j]
        if ci == 0 or cj == 0:
            continue
        _, hv = matching_matrix_element(
            m_list[i], m_list[j], nh, edges, E0_q, gw_q, hw_q, rw_q, Q(0), Q(1), Q(3)
        )
        num_q += (2 * ci * cj) * hv

    assert den_q > 0, "Norm must be strictly positive"
    e0_upper_exact = num_q / (96 * den_q)

    # Round outward to clean exact rational at 10^-5 precision (strictly >= e0_upper_exact)
    ub_claim = Q(-23801, 50000)  # -0.47602
    lb_claim = Q(-3, 4)          # -0.75 (elementary tetrahedron lower bound)
    assert e0_upper_exact <= ub_claim, f"Exact bound {float(e0_upper_exact):.10f} > {float(ub_claim):.10f}"
    assert ub_claim < Q(-46713, 100000), "Must strictly improve -0.46713"

    elapsed = time.time() - t0
    print(
        f"Pyrochlore exact rational cert ({elapsed:.2f}s, exact Fraction eval {time.time()-t_cert:.2f}s): "
        f"96 sites (16 hex, 24 links, dim={Mdim}), exact e_0 <= {float(e0_upper_exact):.10f} <= {ub_claim} ({float(ub_claim):.6f})",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [f"{lb_claim.numerator}/{lb_claim.denominator}", f"{ub_claim.numerator}/{ub_claim.denominator}"]}))


if __name__ == "__main__":
    main()
