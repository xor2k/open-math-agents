#!/usr/bin/env python3
"""
Rigorous zero-float exact-integer Collatz-Wielandt certificate for the residual
entropy configuration constant w of cubic ice (diamond-lattice Eulerian orientations):

    3/2 <= w <= 76117/50000 = 1.52234

Method:
  1. Iterated 1D Schur trace inequality |Tr(K^M)| <= ||K||_F^M along the [110] (u)
     and [1,-1,0] (v) crystal axes of cubic diamond with slab width W = 4 reduces
     w to lambda_max(T4)^{1/64}, where T4 = Y(M23) X(M23) Y(M01) X(M01) is the
     exact 4-layer nonnegative integer transfer operator of the 4-replica width-4x4
     prism on 3^16 = 43,046,721 states.
  2. Untrusted float32 power iteration discovers an approximate Perron vector.
  3. Exact zero-float int64 layer-by-layer ceiling arithmetic certifies strictly
     positive integer vectors v0, v1, v2, v3 >= 1 (with v0 in int32, peak RSS < 800 MB)
     satisfying L_k v_{k-1} <= (P/Q) v_k for k = 1, 2, 3, 4 on all 43,046,721 states,
     together with exact Fraction verification (P/Q)^4 <= (76117/50000)^64.
"""

import json
import sys
from fractions import Fraction
import numpy as np


def build_2replica_1d_chain_int(u_in_list, u_out_list, W):
    """
    Build the exact integer 1D transfer matrix for two replicas of an open
    diamond-lattice chain on [0, W - 1] whose boundary bonds (crossing u = -1/2
    or u = W - 1/2) are constrained to carry identical arrow orientations in both
    replicas. Returns an (S_out^2, S_in^2) int64 matrix where S = 3^(W/2).
    """
    n_in = len(u_in_list)
    n_out = len(u_out_list)
    in_set = {u: idx for idx, u in enumerate(u_in_list)}
    out_set = {u: idx for idx, u in enumerate(u_out_list)}

    bonds = set()
    for u in u_in_list:
        bonds.add((u, u - 1))
        bonds.add((u, u + 1))
    for u in u_out_list:
        bonds.add((u - 1, u))
        bonds.add((u + 1, u))
    bonds = sorted(bonds)

    internal = [b for b in bonds if 0 <= b[0] < W and 0 <= b[1] < W]
    boundary = [b for b in bonds if not (0 <= b[0] < W and 0 <= b[1] < W)]

    p3_in = [3**k for k in range(n_in)]
    p3_out = [3**k for k in range(n_out)]
    bnd_io = [(in_set.get(b[0], -1), out_set.get(b[1], -1)) for b in boundary]
    int_io = [(in_set.get(b[0], -1), out_set.get(b[1], -1)) for b in internal]

    S_in = 3**n_in
    S_out = 3**n_out
    M_2rep = np.zeros((S_out * S_out, S_in * S_in), dtype=np.int64)

    for bm in range(1 << len(boundary)):
        M1 = np.zeros((S_out, S_in), dtype=np.int64)
        base_in = [0] * n_in
        base_out = [0] * n_out
        for bi in range(len(boundary)):
            if (bm >> bi) & 1:
                ii, oi = bnd_io[bi]
                if ii >= 0:
                    base_in[ii] += 1
                if oi >= 0:
                    base_out[oi] += 1
        for im in range(1 << len(internal)):
            ti = list(base_in)
            to = list(base_out)
            for bi in range(len(internal)):
                if (im >> bi) & 1:
                    ii, oi = int_io[bi]
                    if ii >= 0:
                        ti[ii] += 1
                    if oi >= 0:
                        to[oi] += 1
            c = sum(ti[k] * p3_in[k] for k in range(n_in))
            r = sum(to[k] * p3_out[k] for k in range(n_out))
            M1[r, c] += 1
        M_2rep += np.kron(M1, M1)

    return M_2rep


def to_sparse_rows(M):
    rows = []
    for r in range(M.shape[0]):
        cols = np.nonzero(M[r])[0]
        vals = M[r, cols]
        rows.append((r, cols.tolist(), [int(v) for v in vals]))
    return rows


PERM_XY = tuple(iv * 4 + iu for iu in range(4) for iv in range(4))


def swap_xy(arr):
    return np.ascontiguousarray(
        arr.reshape((3,) * 16).transpose(PERM_XY)
    ).reshape(81, 81, 81, 81)


def apply_all4_f32_inplace(A, M_f32):
    """Low-memory in-place float32 application of 81x81 M_f32 to all 4 axes of A."""
    # Axis 0 (chunked over columns)
    flat = A.reshape(81, 531441)
    chunk = 33216
    for c0 in range(0, 531441, chunk):
        c1 = min(c0 + chunk, 531441)
        flat[:, c0:c1] = M_f32 @ flat[:, c0:c1]
    # Axis 1
    for i0 in range(81):
        sl = A[i0].reshape(81, 6561)
        sl[:] = M_f32 @ sl
    # Axis 2
    for i0 in range(81):
        sl = A[i0]  # (81, 81, 81)
        tmp = np.ascontiguousarray(sl.transpose(1, 0, 2)).reshape(81, 6561)
        tmp = (M_f32 @ tmp).reshape(81, 81, 81).transpose(1, 0, 2)
        sl[:] = tmp
    # Axis 3
    MT = np.ascontiguousarray(M_f32.T)
    for i0 in range(81):
        sl = A[i0].reshape(6561, 81)
        sl[:] = sl @ MT
    return A


def sparse_matvec_block(block, sp_M):
    """Exact int64 sparse multiply M @ block where block has shape (81, K)."""
    out = np.zeros_like(block)
    for r, cols, vals in sp_M:
        if not cols:
            continue
        acc = block[cols[0]] * vals[0]
        for c, v in zip(cols[1:], vals[1:]):
            if v == 1:
                acc += block[c]
            else:
                acc += block[c] * v
        out[r] = acc
    return out


def apply_all4_int64_inplace(A, sp_M, max_row_sum):
    """
    Low-memory exact int64 application of sp_M along all 4 axes of A (shape 81^4),
    with explicit overflow guards before every axis step.
    """
    i64_lim = (1 << 63) - 1
    # Axis 0 (chunked over 531,441 columns -> ~21 MB scratch)
    assert int(A.max()) <= i64_lim // max_row_sum, "int64 overflow risk before axis 0"
    flat = A.reshape(81, 531441)
    chunk = 33216
    for c0 in range(0, 531441, chunk):
        c1 = min(c0 + chunk, 531441)
        flat[:, c0:c1] = sparse_matvec_block(flat[:, c0:c1], sp_M)

    # Axis 1 (slice per i0 -> ~4.2 MB scratch)
    assert int(A.max()) <= i64_lim // max_row_sum, "int64 overflow risk before axis 1"
    for i0 in range(81):
        sl = A[i0].reshape(81, 6561)
        sl[:] = sparse_matvec_block(sl, sp_M)

    # Axis 2
    assert int(A.max()) <= i64_lim // max_row_sum, "int64 overflow risk before axis 2"
    for i0 in range(81):
        sl = A[i0]
        tmp = np.ascontiguousarray(sl.transpose(1, 0, 2)).reshape(81, 6561)
        tmp = sparse_matvec_block(tmp, sp_M).reshape(81, 81, 81).transpose(1, 0, 2)
        sl[:] = tmp

    # Axis 3
    assert int(A.max()) <= i64_lim // max_row_sum, "int64 overflow risk before axis 3"
    for i0 in range(81):
        sl = A[i0].reshape(6561, 81)
        tmp = np.ascontiguousarray(sl.T)
        sl[:] = sparse_matvec_block(tmp, sp_M).T

    return A


def ceil_div_mul_to_int32(A_i64, Q_val, P_val):
    """Exact int64 ceiling ceil(A_i64 * Q_val / P_val), checked to fit in int32."""
    i64_lim = (1 << 63) - 1
    i32_lim = (1 << 31) - 1
    mx = int(A_i64.max())
    assert mx <= (i64_lim - P_val) // Q_val, f"int64 overflow in ceil_div_mul: max={mx}"
    out = np.empty(A_i64.shape, dtype=np.int32)
    for i0 in range(81):
        q = (A_i64[i0] * Q_val + (P_val - 1)) // P_val
        assert int(q.max()) <= i32_lim, "int32 overflow in quantized layer vector"
        out[i0] = q.astype(np.int32)
    return out


def main():
    W = 4
    M01_int = build_2replica_1d_chain_int([0, 2], [1, 3], W)
    M23_int = build_2replica_1d_chain_int([1, 3], [0, 2], W)
    assert np.array_equal(M23_int, M01_int.T)

    max_rs01 = int(M01_int.sum(axis=1).max())
    max_rs23 = int(M23_int.sum(axis=1).max())
    sp_M01 = to_sparse_rows(M01_int)
    sp_M23 = to_sparse_rows(M23_int)

    # Exact rational claim: w <= 76117/50000 = 1.52234
    w_lower = Fraction(3, 2)
    w_upper = Fraction(76117, 50000)

    # Per-layer rational bound P/Q satisfying exact inequality (P/Q)^4 <= w_upper^64
    P, Q = 8321211, 10000
    assert Fraction(P, Q) ** 4 <= w_upper ** 64, "Rational bound check failed"

    # Stage 1 (untrusted discovery): 8 float32 power iterations (~172 MB)
    M01_f32 = M01_int.astype(np.float32)
    M23_f32 = M23_int.astype(np.float32)
    u0 = np.ones((81, 81, 81, 81), dtype=np.float32)
    for _ in range(8):
        u0 = swap_xy(u0)
        apply_all4_f32_inplace(u0, M01_f32)
        u0 = swap_xy(u0)
        apply_all4_f32_inplace(u0, M01_f32)
        u0 = swap_xy(u0)
        apply_all4_f32_inplace(u0, M23_f32)
        u0 = swap_xy(u0)
        apply_all4_f32_inplace(u0, M23_f32)
        u0 /= np.float32(u0.max())

    # Quantize to strictly positive int32 vector v0 >= 1 (172 MB)
    SCALE = 10**8
    v0 = np.maximum(1, np.rint(u0 * SCALE).astype(np.int64)).astype(np.int32)
    del u0

    # Stage 2 (exact zero-float int64 certification with monotone repair)
    certified = False
    i64_lim = (1 << 63) - 1
    for rep in range(1, 12):
        # Layer 1: L1 = X(M01) = swap_xy @ Y(M01) @ swap_xy
        cur = swap_xy(v0).astype(np.int64)
        apply_all4_int64_inplace(cur, sp_M01, max_rs01)
        v1 = swap_xy(ceil_div_mul_to_int32(cur, Q, P))
        del cur

        # Layer 2: L2 = Y(M01)
        cur = v1.astype(np.int64)
        del v1
        apply_all4_int64_inplace(cur, sp_M01, max_rs01)
        v2 = ceil_div_mul_to_int32(cur, Q, P)
        del cur

        # Layer 3: L3 = X(M23)
        cur = swap_xy(v2).astype(np.int64)
        del v2
        apply_all4_int64_inplace(cur, sp_M23, max_rs23)
        v3 = swap_xy(ceil_div_mul_to_int32(cur, Q, P))
        del cur

        # Layer 4: L4 = Y(M23)
        cur = v3.astype(np.int64)
        del v3
        apply_all4_int64_inplace(cur, sp_M23, max_rs23)

        # Check exact integer inequality cur * Q <= P * v0 slice-by-slice
        assert int(cur.max()) <= i64_lim // Q, "int64 overflow in final LHS"
        assert int(v0.max()) <= i64_lim // P, "int64 overflow in final RHS"
        n_fail = 0
        for i0 in range(81):
            lhs = cur[i0] * Q
            rhs = v0[i0].astype(np.int64) * P
            bad = lhs > rhs
            cnt = int(np.count_nonzero(bad))
            if cnt:
                n_fail += cnt
                req = ((cur[i0][bad] * Q + (P - 1)) // P)
                assert int(req.max()) <= (1 << 31) - 1, "int32 overflow on repair"
                v0[i0][bad] = req.astype(np.int32)
        del cur
        print(f"exact int64 pass {rep}: n_fail={n_fail}", file=sys.stderr, flush=True)
        if n_fail == 0:
            certified = True
            break

    assert certified, "Exact int64 Collatz-Wielandt certification did not converge"
    assert int(v0.min()) >= 1, "v0 must be strictly positive on every state"

    print(json.dumps({"interval": [f"{w_lower.numerator}/{w_lower.denominator}",
                                   f"{w_upper.numerator}/{w_upper.denominator}"]}))


if __name__ == "__main__":
    main()
