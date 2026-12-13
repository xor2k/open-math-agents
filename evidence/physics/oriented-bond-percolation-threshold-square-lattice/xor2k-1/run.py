#!/usr/bin/env python3
"""Exact integer Lyapunov drift certificate for 2D oriented bond percolation.

Certifies:
    639/1000 <= p_c <= 1
    (0.639   <= p_c <= 1)

Method:
1. Monotone finite-window truncation (window width L = 23, M = 2^22 = 4,194,304 states)
   of the rightmost active site r_t of 2D oriented bond percolation started from the
   half-line (-inf, 0] (Durrett 1984; Belitsky & Ritchie 2006).
2. Untrusted float64 hierarchical warm-start relative value iteration (L = 10 -> 23)
   discovers an approximate Poisson potential h(s).
3. Exact, zero-float int64 certification: h is rounded to an integer vector h_int
   (scale = 10^7), and the 1-step conditional expectation E_p[Delta r + h(S_1) | S_0 = s]
   is upper-bounded rigorously for all 4,194,304 states via L+1 factorized exact integer
   ceiling-division averaging steps with explicit overflow assertions.
4. Verifying max_s (Th_upper[s] - h_int[s]) < SCALE/2 proves alpha(p) <= alpha_L(p) < 1/2,
   which by symmetry implies theta(p) = 0 and hence p_c >= 639/1000.
"""

import json
import numpy as np

P_NUM = 639
P_DEN = 1000
L_TARGET = 23
SCALE = 10**7


def make_tables(L):
    M = 1 << (L - 1)
    N_B = 1 << (L + 1)
    mask_M = M - 1

    # Compute k = ctz(B) for B in 1..N_B-1 using exact integer bit manipulation via lookup on bytes
    lut = np.zeros(256, dtype=np.int8)
    for b in range(1, 256):
        lut[b] = (b & -b).bit_length() - 1

    B_arr = np.arange(N_B, dtype=np.int32)
    b0 = B_arr & 0xFF
    b1 = (B_arr >> 8) & 0xFF
    b2 = (B_arr >> 16) & 0xFF
    k_arr = np.where(b0 != 0, lut[b0], np.where(b1 != 0, 8 + lut[b1], 16 + lut[b2])).astype(np.int32)
    del b0, b1, b2

    delta_int = (1 - k_arr).astype(np.int8)
    delta_int[0] = -L

    avail = L - k_arr
    shifted = B_arr >> (k_arr + 1)
    clamped = np.minimum(avail, L - 1)
    fill = np.where(avail < L - 1, mask_M ^ ((1 << clamped) - 1), 0)
    snew_B = ((shifted | fill) & mask_M).astype(np.int32)
    snew_B[0] = mask_M
    del B_arr, k_arr, avail, shifted, clamped, fill

    # Bit-reversal of 0..M-1 (width L-1)
    rev_s = np.zeros(M, dtype=np.int32)
    idx_M = np.arange(M, dtype=np.int32)
    for bit in range(L - 1):
        rev_s |= ((idx_M >> bit) & 1) << (L - 2 - bit)
    del idx_M

    return delta_int, snew_B, rev_s


def apply_P_flt(F, L, p, rev_s):
    M = 1 << (L - 1)
    p2 = 2.0 * p - p * p
    q1 = 1.0 - p
    q2 = 1.0 - p2

    F2 = F.reshape(1 << L, 2)
    dp = (q1 * F2[:, 0] + p * F2[:, 1]).reshape(1, 1 << L)
    for j in range(1, L):
        n_rows = dp.shape[0]
        rem = dp.shape[1] // 2
        dp3 = dp.reshape(n_rows, rem, 2)
        b0 = dp3[:, :, 0]
        b1 = dp3[:, :, 1]
        new_dp = np.empty((2 * n_rows, rem), dtype=np.float64)
        if j == 1:
            new_dp[0::2, :] = q1 * b0 + p * b1
            new_dp[1::2, :] = q2 * b0 + p2 * b1
        else:
            new_dp[0::4, :] = b0[0::2, :]
            new_dp[1::4, :] = q1 * b0[0::2, :] + p * b1[0::2, :]
            new_dp[2::4, :] = q1 * b0[1::2, :] + p * b1[1::2, :]
            new_dp[3::4, :] = q2 * b0[1::2, :] + p2 * b1[1::2, :]
        dp = new_dp
    out = np.empty(M, dtype=np.float64)
    out[0::2] = q1 * dp[0::2, 0] + p * dp[0::2, 1]
    out[1::2] = q2 * dp[1::2, 0] + p2 * dp[1::2, 1]
    return out[rev_s]


def certify_exact_int64(h_flt, L, p_num, p_den, delta_int, snew_B, rev_s):
    """Exact zero-float int64 ceiling-division certification of alpha_L(p) < 1/2."""
    M = 1 << (L - 1)
    Q = int(p_den)
    P = int(p_num)
    assert 0 < P < Q
    D = Q * Q
    w1_0, w1_1 = Q * (Q - P), Q * P
    w2_0, w2_1 = (Q - P) * (Q - P), 2 * Q * P - P * P
    assert w1_0 >= 0 and w1_1 >= 0 and w1_0 + w1_1 == D
    assert w2_0 >= 0 and w2_1 >= 0 and w2_0 + w2_1 == D

    h_int = np.rint(h_flt * SCALE).astype(np.int64)
    F_int = SCALE * delta_int.astype(np.int64) + h_int[snew_B]

    # Strict int64 overflow check before any multiplication:
    # At every step j, values stay within [min(F_int), max(F_int) + L + 1], so
    # |w0 * b0 + w1 * b1 + (D - 1)| <= D * (max_abs + L + 2).
    max_abs = int(np.max(np.abs(F_int)))
    assert (max_abs + L + 2) * D < (1 << 62), f"int64 overflow risk: max_abs={max_abs}, D={D}"

    # Verify exact signed ceiling-division identity on negative and positive edge cases
    assert (-7 + 4 - 1) // 4 == -1 and (-8 + 4 - 1) // 4 == -2 and (7 + 4 - 1) // 4 == 2

    def cdiv(num):
        return (num + (D - 1)) // D

    F2 = F_int.reshape(1 << L, 2)
    dp = cdiv(w1_0 * F2[:, 0] + w1_1 * F2[:, 1]).reshape(1, 1 << L)
    del F_int, F2
    for j in range(1, L):
        n_rows = dp.shape[0]
        rem = dp.shape[1] // 2
        dp3 = dp.reshape(n_rows, rem, 2)
        b0 = dp3[:, :, 0]
        b1 = dp3[:, :, 1]
        new_dp = np.empty((2 * n_rows, rem), dtype=np.int64)
        if j == 1:
            new_dp[0::2, :] = cdiv(w1_0 * b0 + w1_1 * b1)
            new_dp[1::2, :] = cdiv(w2_0 * b0 + w2_1 * b1)
        else:
            new_dp[0::4, :] = b0[0::2, :]
            new_dp[1::4, :] = cdiv(w1_0 * b0[0::2, :] + w1_1 * b1[0::2, :])
            new_dp[2::4, :] = cdiv(w1_0 * b0[1::2, :] + w1_1 * b1[1::2, :])
            new_dp[3::4, :] = cdiv(w2_0 * b0[1::2, :] + w2_1 * b1[1::2, :])
        dp = new_dp

    out = np.empty(M, dtype=np.int64)
    out[0::2] = cdiv(w1_0 * dp[0::2, 0] + w1_1 * dp[0::2, 1])
    out[1::2] = cdiv(w2_0 * dp[1::2, 0] + w2_1 * dp[1::2, 1])
    del dp
    Th_upper = out[rev_s]
    del out

    max_diff = int(np.max(Th_upper - h_int))
    assert max_diff < SCALE // 2, f"Certification failed: max_diff={max_diff} >= {SCALE // 2}"
    return max_diff


def main():
    p_flt = P_NUM / P_DEN
    h = None
    delta_int = snew_B = rev_s = None

    # Hierarchical warm-start discovery L = 10 -> L_TARGET
    for L in range(10, L_TARGET + 1):
        del delta_int, snew_B, rev_s
        delta_int, snew_B, rev_s = make_tables(L)
        if h is None:
            h = np.zeros(1 << (L - 1), dtype=np.float64)
        else:
            h = np.concatenate([h, h])

        max_it = 120 if L == 10 else (75 if L < L_TARGET else 150)
        for _ in range(max_it):
            F = delta_int.astype(np.float64)
            F += h[snew_B]
            Th = apply_P_flt(F, L, p_flt, rev_s)
            del F
            diff = Th - h
            dmax = float(np.max(diff))
            dmin = float(np.min(diff))
            h = Th - Th[0]
            del Th, diff
            if L == L_TARGET and dmax < 0.5 - 5e-5:
                break
            if L < L_TARGET and (dmax - dmin) < 5e-5:
                break

    # Exact, zero-float int64 Lyapunov drift certification at L = L_TARGET
    certify_exact_int64(h, L_TARGET, P_NUM, P_DEN, delta_int, snew_B, rev_s)
    print(json.dumps({"interval": [f"{P_NUM}/{P_DEN}", "1"]}))


if __name__ == "__main__":
    main()
