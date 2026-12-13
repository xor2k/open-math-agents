#!/usr/bin/env python3
"""
Exact zero-float int64 Dynkin/Poisson supermartingale certificate for the
lower bound
    lambda_c >= 1569/1000 = 1.569
on the critical infection rate of the basic one-dimensional nearest-neighbour
contact process on Z (recovery rate 1, infection rate lambda per neighbour).

Method (see README.md):
1. Couple the half-line contact process xi_t^{(-inf, 0]} with the re-infected
   process B_t that permanently holds all sites at distance >= L = 22 behind
   its rightmost particle R_t infected. By attractiveness, r_t <= R_t.
2. Relative to R_t, B_t is an irreducible finite-state continuous-time Markov
   chain on S = {0, 1}^{L-1} (N = 2^21 = 2,097,152 states) with generator
   Q_lambda and instantaneous drift d_lambda(s) = lambda - j(s).
3. Stage 1 (untrusted discovery): Anderson-accelerated diagonal-preconditioned
   fixed-point iteration in float32 finds an approximate Poisson potential phi.
4. Stage 2 (exact zero-float int64 verification): Quantize phi to an integer
   vector phi_int with scale S_int = 10^6, assert an explicit int64 overflow
   bound, and verify in exact integer arithmetic (zero floats) for every state
   s in {0, ..., 2^21 - 1} that
       p*(phi_int[inf0(s)] - phi_int[s]) + q*(phi_int[rec0(s)] - phi_int[s])
       + sum_{k=1}^{L-1} r_k(s)*(phi_int[s ^ e_k] - phi_int[s])
       + S_int*(p - q*j(s)) <= -1
   for lambda = p/q = 1569/1000. This proves alpha_L(lambda) < 0, hence
   r_t -> -inf a.s., l_t -> +inf a.s., rho(lambda) = 0, and lambda_c >= 1569/1000.
5. Combined with Liggett (1995) upper bound lambda_c <= 1942/1000, we output
   {"interval": ["1569/1000", "1942/1000"]}.
"""

from fractions import Fraction
import gc
import json
import sys
import numpy as np


def main() -> None:
    L = 22
    M = L - 1
    N = 1 << M  # 2,097,152 states
    MASK = N - 1

    p, q = 1569, 1000
    lam = p / q
    lam_lower = Fraction(p, q)
    lam_upper = Fraction(1942, 1000)

    # State indices s in {0, ..., N - 1}
    s = np.arange(N, dtype=np.int32)

    # j(s) = min{k in 1..L : eta(k) == 1}, with eta(k) = bit (k-1) of s and eta(L) = 1
    j = np.full(N, L, dtype=np.int32)
    for b in range(M - 1, -1, -1):
        j[((s >> b) & 1) == 1] = b + 1

    # Target state on recovery of rightmost particle R_t (rate 1, drift -j)
    rec0_tgt = np.where(
        j < L,
        (s >> j) | (MASK ^ ((1 << np.maximum(0, M - j)) - 1)),
        MASK,
    ).astype(np.int32)

    # Target state on infection of R_t + 1 (rate lambda, drift +1)
    inf0_tgt = ((s << 1) | 1) & MASK

    # Stage 1 (untrusted discovery): float32 Anderson-accelerated Poisson solver
    d = np.float32(lam) - j.astype(np.float32)
    exit_r = np.full(N, 1.0 + lam, dtype=np.float32)
    for b in range(M):
        bit = (s >> b) & 1
        left = 1 if b == 0 else ((s >> (b - 1)) & 1)
        right = 1 if b == M - 1 else ((s >> (b + 1)) & 1)
        exit_r += np.where(bit == 1, np.float32(1.0), np.float32(lam) * (left + right))
    inv_exit = (1.0 / exit_r).astype(np.float32)

    def apply_Q_plus_d(phi_vec: np.ndarray) -> np.ndarray:
        out = np.float32(lam) * phi_vec[inf0_tgt] + phi_vec[rec0_tgt] - exit_r * phi_vec + d
        for b in range(M):
            bit = (s >> b) & 1
            left = 1 if b == 0 else ((s >> (b - 1)) & 1)
            right = 1 if b == M - 1 else ((s >> (b + 1)) & 1)
            rate = np.where(bit == 1, np.float32(1.0), np.float32(lam) * (left + right))
            out += rate * phi_vec[s ^ (1 << b)]
        return out

    phi = np.zeros(N, dtype=np.float32)
    X_hist = []
    F_hist = []
    m_hist = 5
    converged = False
    for it in range(1, 201):
        res = apply_Q_plus_d(phi)
        mx = float(np.max(res))
        mn = float(np.min(res))
        if it % 25 == 0 or mx < -5e-4:
            print(f"Anderson iter {it:3d}: res in [{mn:+.6f}, {mx:+.6f}]", file=sys.stderr, flush=True)
        if mx < -5e-4:
            converged = True
            break
        alpha_est = 0.5 * (mx + mn)
        f = inv_exit * (res - np.float32(alpha_est))
        f[0] = np.float32(0.0)
        g_new = phi + f
        g_new -= g_new[0]

        if F_hist:
            X_hist.append(phi.copy())
            F_hist.append(f.copy())
            if len(F_hist) > m_hist + 1:
                X_hist.pop(0)
                F_hist.pop(0)
            k = len(F_hist) - 1
            dF = np.column_stack([F_hist[i + 1] - F_hist[i] for i in range(k)]).astype(np.float64)
            dX = np.column_stack([X_hist[i + 1] - X_hist[i] for i in range(k)]).astype(np.float64)
            G = dF.T @ dF + 1e-10 * np.eye(k)
            rhs = dF.T @ f.astype(np.float64)
            gamma = np.linalg.solve(G, rhs)
            phi = (g_new.astype(np.float64) - (dX + dF) @ gamma).astype(np.float32)
            phi -= phi[0]
        else:
            X_hist.append(phi.copy())
            F_hist.append(f.copy())
            phi = g_new

    assert converged, "Float32 Poisson discovery did not reach negative drift"
    del X_hist, F_hist, exit_r, inv_exit, d
    gc.collect()

    # Stage 2 (exact zero-float int64 verification across all 2,097,152 states)
    S_int = 10**6
    phi_i = np.rint(phi.astype(np.float64) * S_int).astype(np.int64)
    del phi
    gc.collect()

    # Conservative exact overflow check: sum of |rate_i * (phi_i[s'] - phi_i[s])| + |S_int*(p - q*j)| < 2^62
    p_max = int(np.max(np.abs(phi_i)))
    max_rate_sum = (2 * M + 1) * p + q
    max_abs_sum = 2 * p_max * max_rate_sum + S_int * (p + q * L)
    assert max_abs_sum < (1 << 62), f"int64 overflow risk: {max_abs_sum}"

    CHUNK = 262_144
    n_fail = 0
    max_lhs = -(1 << 62)
    for s0 in range(0, N, CHUNK):
        s1 = min(N, s0 + CHUNK)
        sc = s[s0:s1]
        pc = phi_i[s0:s1]
        acc = p * (phi_i[inf0_tgt[s0:s1]] - pc) + q * (phi_i[rec0_tgt[s0:s1]] - pc)
        for b in range(M):
            bit = (sc >> b) & 1
            left = 1 if b == 0 else ((sc >> (b - 1)) & 1)
            right = 1 if b == M - 1 else ((sc >> (b + 1)) & 1)
            r_int = np.where(bit == 1, q, p * (left + right)).astype(np.int64)
            acc += r_int * (phi_i[sc ^ (1 << b)] - pc)
        acc += S_int * (p - q * j[s0:s1].astype(np.int64))
        cmax = int(np.max(acc))
        if cmax > max_lhs:
            max_lhs = cmax
        n_fail += int(np.count_nonzero(acc > -1))

    print(f"Exact int64 audit (N={N:,}): max_lhs={max_lhs} <= -1, n_fail={n_fail}", file=sys.stderr, flush=True)
    assert n_fail == 0 and max_lhs <= -1, f"Exact int64 certificate failed on {n_fail} states"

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
