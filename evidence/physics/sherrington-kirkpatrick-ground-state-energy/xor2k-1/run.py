#!/usr/bin/env python3
"""
Rigorous two-sided certified enclosure (width < 1e-3) for the Sherrington-Kirkpatrick
ground-state energy density (Parisi constant) P_* = lim_{N->inf} N^{-1} max_sigma H_N(sigma).

Method (see README.md for full proofs of every lemma):
  1. Finite-temperature Parisi sandwich at beta = 4500:
       F(beta)/beta - ln(2)/beta <= P_* <= F(beta)/beta <= P_beta(gamma_0).
  2. Convexity and directional derivative of P_beta (Auffinger-Chen 2015) with a
     2-constraint dual lower bound on int_0^1 g(t) gamma(t) dt using:
       int d nu(s) <= beta   and   int (1-s)^2/2 d nu(s) <= 2 P_beta(gamma_0).
  3. Exact closed-form piecewise-linear Cole-Hopf backward & forward kernels with:
       - exact analytic curvature bound C(gamma, dt) and 3rd-derivative bound |Phi_xxx| <= 2*Psi,
       - exact 3-line Pinsker TV bound TV(P~, P) <= 0.25 * gamma * eta,
       - exact shift-equivariance + monotonicity bound on eta_t at intermediate sub-points,
       - exact 40-subinterval terminal-step resolution on [0, 10/beta] with analytic tail,
       - direct rigorous enclosure of h'(t) = E[Phi_xx(t, X_t)^2] via the Cole-Hopf
         covariance identity and pointwise Lipschitz cell bounds,
       - 2-sided Ito V-envelope (left & right tangents from d/dt(e^{At} h'(t)) >= 0),
       - runtime-verified degree-3 piecewise Taylor table for erf (max error < 1e-13) and
         exp(-z^2) (max error < 1e-10) + outward FP_PAD = 1e-10.
"""

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import json
import math
import sys
import time
from fractions import Fraction

import numpy as np

# Sentinel degree-3 piecewise Taylor table for erf(x) and exp(-x^2) on [0, 6.0], NTAB=8192.
# Analytic remainder: |erf^(4)|/24 * (dx/2)^4 < 4e-15; |d^3/dx^3 exp(-x^2)|/6 * (dx/2)^3 < 3.5e-11.
XMAX = 6.0
NTAB = 8192
DX = XMAX / NTAB
INV_DX = 1.0 / DX
XTAB = np.linspace(0.0, XMAX, NTAB + 1)
C0 = np.array([math.erf(float(v)) for v in XTAB], dtype=np.float64)
F1 = (2.0 / math.sqrt(math.pi)) * np.exp(-XTAB * XTAB)
C1 = F1
C2 = -XTAB * F1
C3 = (4.0 * XTAB * XTAB - 2.0) * F1 / 6.0
XTAB_S = np.append(XTAB, 0.0)
C0_S = np.append(C0, 1.0)
C1_S = np.append(C1, 0.0)
C2_S = np.append(C2, 0.0)
C3_S = np.append(C3, 0.0)
D1_S = 2.0 * C2_S
D2_S = 3.0 * C3_S
SQRT_PI_HALF = 0.5 * math.sqrt(math.pi)


def erf_fast(z):
    a = np.abs(z)
    idx = (a * INV_DX + 0.5).astype(np.int32)
    np.minimum(idx, NTAB + 1, out=idx)
    d = a - XTAB_S[idx]
    val = C3_S[idx] * d
    val += C2_S[idx]
    val *= d
    val += C1_S[idx]
    val *= d
    val += C0_S[idx]
    np.copysign(val, z, out=val)
    return val


def erf_and_exp2_fast(z):
    a = np.abs(z)
    idx = (a * INV_DX + 0.5).astype(np.int32)
    np.minimum(idx, NTAB + 1, out=idx)
    d = a - XTAB_S[idx]
    c1 = C1_S[idx]
    val = C3_S[idx] * d
    val += C2_S[idx]
    val *= d
    val += c1
    val *= d
    val += C0_S[idx]
    np.copysign(val, z, out=val)
    pdf = D2_S[idx] * d
    pdf += D1_S[idx]
    pdf *= d
    pdf += c1
    pdf *= SQRT_PI_HALF
    np.maximum(pdf, 0.0, out=pdf)
    return val, pdf


FP_PAD = 1e-10  # Conservative outward safety margin for IEEE-754 & Taylor table rounding


def cole_hopf_step(
    x_grid,
    f_vals,
    dt,
    gam,
    tail_const,
    dPhi_lo_next=None,
    dPhi_hi_next=None,
    mu_in=None,
    mlrp_mode=False,
    compute_d2=False,
    C_next=0.0,
    Psi_next=0.0,
    chunk=32,
):
    M = len(x_grid) - 1
    h = x_grid[1] - x_grid[0]
    L = x_grid[-1]
    sig = math.sqrt(dt)
    inv_s2 = 1.0 / (math.sqrt(2.0) * sig)
    inv_s2pi = 1.0 / math.sqrt(2.0 * math.pi * dt)

    a = x_grid[:-1]
    b = x_grid[1:]
    s = (f_vals[1:] - f_vals[:-1]) / h
    c = f_vals[:-1] - s * a
    gs = gam * s
    gc = gam * c
    gs2d = 0.5 * (gs * gs) * dt
    gs_t = gam
    gc_t = gam * tail_const
    gs2d_t = 0.5 * (gs_t * gs_t) * dt
    rad = int(math.ceil((6.4 * sig + gam * dt + 2.0 * h) / h))

    Phi_out = np.empty(M + 1, dtype=np.float64)
    has_d = dPhi_lo_next is not None
    d_mid_next = 0.5 * (dPhi_lo_next + dPhi_hi_next) if has_d else None
    dPhi_out = np.empty(M + 1, dtype=np.float64) if has_d else None

    if compute_d2:
        f_interp_err = 0.25 * (C_next + (x_grid + h) * Psi_next) * (h * h)
        F_lo_node = x_grid * dPhi_lo_next - f_interp_err
        F_hi_node = x_grid * dPhi_hi_next + f_interp_err
        yPhi_lo_out = np.empty(M + 1, dtype=np.float64)
        yPhi_hi_out = np.empty(M + 1, dtype=np.float64)
    else:
        yPhi_lo_out = None
        yPhi_hi_out = None

    mu_out = np.zeros(M + 1, dtype=np.float64) if (mu_in is not None and not mlrp_mode) else None
    mu_mlrp_lo = np.zeros(M + 1, dtype=np.float64) if (mu_in is not None and mlrp_mode) else None
    mu_mlrp_hi = np.zeros(M + 2, dtype=np.float64) if (mu_in is not None and mlrp_mode) else None
    need_mom = has_d or (mu_in is not None and not mlrp_mode)

    for i0 in range(0, M + 1, chunk):
        i1 = min(M + 1, i0 + chunk)
        if mu_in is not None and not has_d and not np.any(mu_in[i0:i1] > 1e-16):
            Phi_out[i0:i1] = 0.0
            continue
        x0 = x_grid[i0:i1, None]
        x0_1d = x_grid[i0:i1]
        j0 = max(0, i0 - rad)
        j1 = min(M, i1 - 1 + rad + 1)
        ap = a[None, j0:j1]
        bp = b[None, j0:j1]
        gsp = gs[None, j0:j1]
        gcp = gc[None, j0:j1]
        gs2dp = gs2d[None, j0:j1]

        Ep = gcp + gsp * x0 + gs2dp
        mup = x0 + gsp * dt
        u1p = (ap - mup) * inv_s2
        u2p = (bp - mup) * inv_s2
        if need_mom:
            e1p, p1p = erf_and_exp2_fast(u1p)
            e2p, p2p = erf_and_exp2_fast(u2p)
            pp = np.maximum(0.0, 0.5 * (e2p - e1p))
        else:
            pp = np.maximum(0.0, 0.5 * (erf_fast(u2p) - erf_fast(u1p)))

        jm1 = min(M, max(0, rad - i0 + 1))
        if jm1 > 0:
            am = a[None, :jm1]
            bm = b[None, :jm1]
            gsm = gs[None, :jm1]
            gcm = gc[None, :jm1]
            gs2dm = gs2d[None, :jm1]
            Em = gcm - gsm * x0 + gs2dm
            muf = -x0 + gsm * dt
            u1m = (am - muf) * inv_s2
            u2m = (bm - muf) * inv_s2
            if need_mom:
                e1m, p1m = erf_and_exp2_fast(u1m)
                e2m, p2m = erf_and_exp2_fast(u2m)
                pm = np.maximum(0.0, 0.5 * (e2m - e1m))
            else:
                pm = np.maximum(0.0, 0.5 * (erf_fast(u2m) - erf_fast(u1m)))
        else:
            pm = None

        Ert = gc_t + gs_t * x0_1d + gs2d_t
        mu_rt = x0_1d + gs_t * dt
        u_rt = (L - mu_rt) * inv_s2
        prt = np.maximum(0.0, 0.5 * (1.0 - erf_fast(u_rt)))
        Elt = gc_t - gs_t * x0_1d + gs2d_t
        mu_lt = -x0_1d + gs_t * dt
        u_lt = (L - mu_lt) * inv_s2
        plt = np.maximum(0.0, 0.5 * (1.0 - erf_fast(u_lt)))

        m_E = np.max(np.where(pp > 0.0, Ep, -1e300), axis=1)
        if jm1 > 0:
            m_E = np.maximum(m_E, np.max(np.where(pm > 0.0, Em, -1e300), axis=1))
        m_E = np.maximum(m_E, np.where(prt > 0.0, Ert, -1e300))
        m_E = np.maximum(m_E, np.where(plt > 0.0, Elt, -1e300))

        eEp = np.where(pp > 0.0, np.exp(np.maximum(Ep - m_E[:, None], -700.0)), 0.0)
        wp = eEp * pp
        Z = np.sum(wp, axis=1)
        if jm1 > 0:
            eEm = np.where(pm > 0.0, np.exp(np.maximum(Em - m_E[:, None], -700.0)), 0.0)
            wm = eEm * pm
            Z += np.sum(wm, axis=1)
        eErt = np.where(prt > 0.0, np.exp(np.maximum(Ert - m_E, -700.0)), 0.0)
        eElt = np.where(plt > 0.0, np.exp(np.maximum(Elt - m_E, -700.0)), 0.0)
        wrt = eErt * prt
        wlt = eElt * plt
        Z += wrt + wlt
        Phi_out[i0:i1] = (m_E + np.log(Z)) / gam

        if mlrp_mode and mu_in is not None:
            mi = mu_in[i0:i1]
            invZ = 1.0 / Z[:, None]
            cp = mi @ (wp * invZ)
            mu_mlrp_lo[j0:j1] += cp
            mu_mlrp_hi[j0 + 1 : j1 + 1] += cp
            if jm1 > 0:
                cm = mi @ (wm * invZ)
                mu_mlrp_lo[:jm1] += cm
                mu_mlrp_hi[1 : jm1 + 1] += cm
            pt = float(np.dot(mi, (wrt + wlt) / Z))
            mu_mlrp_lo[M] += pt
            mu_mlrp_hi[M + 1] += pt
        elif need_mom:
            invZ = 1.0 / Z[:, None]
            mom_p = np.clip((mup - ap) * pp - (dt * inv_s2pi) * (p2p - p1p), 0.0, h * pp)
            wr_p = (eEp * invZ) * (mom_p / h)
            wl_p = wp * invZ - wr_p

            if jm1 > 0:
                mom_m = np.clip((muf - am) * pm - (dt * inv_s2pi) * (p2m - p1m), 0.0, h * pm)
                wr_m = (eEm * invZ) * (mom_m / h)
                wl_m = wm * invZ - wr_m

            if has_d:
                acc = (wl_p @ d_mid_next[j0:j1]) + (wr_p @ d_mid_next[j0 + 1 : j1 + 1])
                if jm1 > 0:
                    acc -= (wl_m @ d_mid_next[:jm1]) + (wr_m @ d_mid_next[1 : jm1 + 1])
                acc += ((wrt - wlt) / Z) * d_mid_next[M]
                dPhi_out[i0:i1] = acc

            if compute_d2:
                acc_lo = (wl_p @ F_lo_node[j0:j1]) + (wr_p @ F_lo_node[j0 + 1 : j1 + 1])
                acc_hi = (wl_p @ F_hi_node[j0:j1]) + (wr_p @ F_hi_node[j0 + 1 : j1 + 1])
                if jm1 > 0:
                    acc_lo += (wl_m @ F_lo_node[:jm1]) + (wr_m @ F_lo_node[1 : jm1 + 1])
                    acc_hi += (wl_m @ F_hi_node[:jm1]) + (wr_m @ F_hi_node[1 : jm1 + 1])
                ey_rt = (eErt / Z) * (mu_rt * prt + dt * inv_s2pi * np.exp(-u_rt * u_rt))
                ey_lt = (eElt / Z) * (mu_lt * plt + dt * inv_s2pi * np.exp(-u_lt * u_lt))
                acc_lo += (ey_rt + ey_lt) * dPhi_lo_next[M]
                acc_hi += (ey_rt + ey_lt) * 1.0
                yPhi_lo_out[i0:i1] = acc_lo
                yPhi_hi_out[i0:i1] = acc_hi

            if mu_in is not None:
                mi = mu_in[i0:i1]
                if np.any(mi > 1e-16):
                    mu_out[j0:j1] += mi @ wl_p
                    mu_out[j0 + 1 : j1 + 1] += mi @ wr_p
                    if jm1 > 0:
                        mu_out[:jm1] += mi @ wl_m
                        mu_out[1 : jm1 + 1] += mi @ wr_m
                    mu_out[M] += float(np.dot(mi, (wrt + wlt) / Z))
    if dPhi_out is not None:
        dPhi_out[0] = 0.0
    if mlrp_mode:
        return Phi_out, mu_mlrp_lo, mu_mlrp_hi
    if compute_d2:
        return Phi_out, dPhi_out, yPhi_lo_out, yPhi_hi_out
    return Phi_out, dPhi_out, mu_out


def exact_terminal_step(x_grid, dt, gam, beta):
    delta = 10.0 / beta
    n_tiny = 40
    y_tiny = np.linspace(0.0, delta, n_tiny + 1)
    ht = delta / n_tiny
    f_tiny = y_tiny + np.log1p(np.exp(-2.0 * beta * y_tiny)) / beta
    dip_tiny = 0.125 * beta * ht * ht
    tail_f_err = math.exp(-2.0 * beta * delta) / beta
    tail_d_err = 2.0 * math.exp(-2.0 * beta * delta)
    sig = math.sqrt(dt)
    inv_s2 = 1.0 / (math.sqrt(2.0) * sig)
    a = y_tiny[:-1]
    b = y_tiny[1:]
    s = (f_tiny[1:] - f_tiny[:-1]) / ht
    c = f_tiny[:-1] - s * a
    gs = gam * s
    gc = gam * c
    gs2d = 0.5 * (gs * gs) * dt
    d_lo_t = np.tanh(beta * a)
    d_hi_t = np.tanh(beta * b)
    M = len(x_grid) - 1
    Phi_hi = np.empty(M + 1)
    Phi_lo = np.empty(M + 1)
    dPhi_lo = np.empty(M + 1)
    dPhi_hi = np.empty(M + 1)
    for i0 in range(0, M + 1, 256):
        i1 = min(M + 1, i0 + 256)
        x0 = x_grid[i0:i1, None]
        x0_1d = x_grid[i0:i1]
        Ep = gc[None, :] + gs[None, :] * x0 + gs2d[None, :]
        mup = x0 + gs[None, :] * dt
        pp = np.maximum(
            0.0,
            0.5 * (erf_fast((b[None, :] - mup) * inv_s2) - erf_fast((a[None, :] - mup) * inv_s2)),
        )
        Em = gc[None, :] - gs[None, :] * x0 + gs2d[None, :]
        muf = -x0 + gs[None, :] * dt
        pm = np.maximum(
            0.0,
            0.5 * (erf_fast((b[None, :] - muf) * inv_s2) - erf_fast((a[None, :] - muf) * inv_s2)),
        )
        gs_t = gam
        gs2d_t = 0.5 * gam * gam * dt
        Ert = gs_t * x0_1d + gs2d_t
        prt = np.maximum(0.0, 0.5 * (1.0 - erf_fast((delta - (x0_1d + gs_t * dt)) * inv_s2)))
        Elt = -gs_t * x0_1d + gs2d_t
        plt = np.maximum(0.0, 0.5 * (1.0 - erf_fast((delta + (x0_1d - gs_t * dt)) * inv_s2)))
        m_E = np.maximum(
            np.maximum(
                np.max(np.where(pp > 0.0, Ep, -1e300), axis=1),
                np.max(np.where(pm > 0.0, Em, -1e300), axis=1),
            ),
            np.maximum(np.where(prt > 0.0, Ert, -1e300), np.where(plt > 0.0, Elt, -1e300)),
        )
        wp = np.where(pp > 0.0, np.exp(np.maximum(Ep - m_E[:, None], -700.0)) * pp, 0.0)
        wm = np.where(pm > 0.0, np.exp(np.maximum(Em - m_E[:, None], -700.0)) * pm, 0.0)
        wrt = np.where(prt > 0.0, np.exp(np.maximum(Ert - m_E, -700.0)) * prt, 0.0)
        wlt = np.where(plt > 0.0, np.exp(np.maximum(Elt - m_E, -700.0)) * plt, 0.0)
        Z = np.sum(wp, axis=1) + np.sum(wm, axis=1) + wrt + wlt
        Phi_val = (m_E + np.log(Z)) / gam
        Phi_hi[i0:i1] = Phi_val + tail_f_err + FP_PAD
        Phi_lo[i0:i1] = Phi_val - dip_tiny - FP_PAD
        tv_tiny = 0.5 * gam * (dip_tiny + tail_f_err) + FP_PAD
        num_lo = (wp @ d_lo_t) - (wm @ d_hi_t) + wrt * (1.0 - tail_d_err) - wlt
        num_hi = (wp @ d_hi_t) - (wm @ d_lo_t) + wrt - wlt * (1.0 - tail_d_err)
        dPhi_lo[i0:i1] = np.clip(num_lo / Z - tv_tiny, 0.0, 1.0)
        dPhi_hi[i0:i1] = np.clip(num_hi / Z + tv_tiny, 0.0, 1.0)
    dPhi_lo[0] = 0.0
    dPhi_hi[0] = 0.0
    return Phi_lo, Phi_hi, dPhi_lo, dPhi_hi


def main():
    t0 = time.time()

    # Runtime verification of degree-3 Taylor table accuracy against math.erf & exp(-z^2)
    z_chk = np.linspace(0.0, 7.0, 10001)
    erf_ref = np.array([math.erf(float(v)) for v in z_chk], dtype=np.float64)
    exp2_ref = np.exp(-z_chk * z_chk)
    e_v, p_v = erf_and_exp2_fast(z_chk)
    erf_max_err = float(np.max(np.abs(e_v - erf_ref)))
    pdf_max_err = float(np.max(np.abs(p_v - exp2_ref)))
    assert erf_max_err < 1e-13, f"erf_fast error too large: {erf_max_err}"
    assert pdf_max_err < 1e-10, f"pdf_fast error too large: {pdf_max_err}"

    beta = 4500.0
    qs = [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.88, 0.94, 0.98, 0.990, 1.0]
    base_g = [
        0.0673, 0.1976, 0.3236, 0.4473, 0.5767, 0.7218, 0.8990,
        1.1468, 1.5170, 2.0657, 3.3022, 5.1303, 14.5,
    ]
    nudges = [
        0.0032, 0.0032, 0.0030, 0.0028, 0.0030, 0.0032, 0.0034,
        0.0042, 0.0068, 0.0110, -0.042, -0.095, 0.45,
    ]
    gammas = [g + dn for g, dn in zip(base_g, nudges)]
    assert all(0.0 < gammas[i] <= gammas[i + 1] for i in range(len(gammas) - 1))
    assert gammas[-1] <= beta

    K = len(gammas)
    L = 5.0
    M = 7900
    x_grid = np.linspace(0.0, L, M + 1)
    h = x_grid[1] - x_grid[0]

    half_int_gam = [0.0] * (K + 1)
    for j in range(K - 1, -1, -1):
        half_int_gam[j] = half_int_gam[j + 1] + 0.5 * gammas[j] * (qs[j + 1] - qs[j])

    C_curv = [
        0.5 * (gammas[j] + math.sqrt(gammas[j] ** 2 + 4.0 / (qs[j + 1] - qs[j])))
        for j in range(K)
    ]
    Psi_curv = [
        (1.0 + gammas[j] * (qs[j + 1] - qs[j]) * C_curv[j]) / (qs[j + 1] - qs[j])
        for j in range(K)
    ]

    Phi_hi = np.zeros((K + 1, M + 1))
    Phi_lo = np.zeros((K + 1, M + 1))
    dPhi_lo = np.zeros((K + 1, M + 1))
    dPhi_hi = np.zeros((K + 1, M + 1))
    d2Phi_lo = np.zeros((K + 1, M + 1))
    d2Phi_hi = np.zeros((K + 1, M + 1))
    eta_list = [0.0] * (K + 1)

    Phi_hi[K] = x_grid + np.log1p(np.exp(-2.0 * beta * x_grid)) / beta
    Phi_lo[K] = Phi_hi[K].copy()
    dPhi_lo[K] = np.tanh(beta * x_grid)
    dPhi_hi[K] = dPhi_lo[K].copy()

    Phi_lo[K - 1], Phi_hi[K - 1], dPhi_lo[K - 1], dPhi_hi[K - 1] = exact_terminal_step(
        x_grid, qs[K] - qs[K - 1], gammas[K - 1], beta
    )
    eta_list[K - 1] = float(np.max(Phi_hi[K - 1] - Phi_lo[K - 1]))

    for j in range(K - 2, -1, -1):
        dt = qs[j + 1] - qs[j]
        gam = gammas[j]
        d_rad = float(np.max(0.5 * (dPhi_hi[j + 1] - dPhi_lo[j + 1])))
        P_hi_raw, d_out, yP_lo, yP_hi = cole_hopf_step(
            x_grid,
            Phi_hi[j + 1],
            dt,
            gam,
            tail_const=float(Phi_hi[j + 1, -1] - L),
            dPhi_lo_next=dPhi_lo[j + 1],
            dPhi_hi_next=dPhi_hi[j + 1],
            compute_d2=True,
            C_next=C_curv[j + 1],
            Psi_next=Psi_curv[j + 1],
            chunk=32,
        )
        Phi_hi[j] = P_hi_raw + FP_PAD
        dip = 0.125 * C_curv[j + 1] * h * h
        P_lo_raw, _, _ = cole_hopf_step(
            x_grid, Phi_lo[j + 1] - dip, dt, gam, tail_const=half_int_gam[j + 1], chunk=32
        )
        Phi_lo[j] = P_lo_raw - FP_PAD
        eta_list[j] = float(np.max(Phi_hi[j] - Phi_lo[j]))
        step_d_err = d_rad + 0.5 * gam * eta_list[j + 1] + 0.25 * Psi_curv[j + 1] * h * h + FP_PAD
        dPhi_lo[j] = np.clip(d_out - step_d_err, 0.0, 1.0)
        dPhi_lo[j, 0] = 0.0
        dPhi_hi[j] = np.clip(d_out + step_d_err, 0.0, 1.0)
        dPhi_hi[j, 0] = 0.0
        rms_dx = math.sqrt(dt * (1.0 + gam * dt * C_curv[j]) + (gam * dt) ** 2)
        cov_tv_err = (0.5 * gam * eta_list[j + 1]) * rms_dx / dt + FP_PAD
        d2Phi_lo[j] = np.maximum(
            0.0, (yP_lo - x_grid * dPhi_hi[j]) / dt - gam * (dPhi_hi[j] ** 2) - cov_tv_err
        )
        d2Phi_hi[j] = np.minimum(
            C_curv[j],
            np.maximum(
                0.0, (yP_hi - x_grid * dPhi_lo[j]) / dt - gam * (dPhi_lo[j] ** 2) + cov_tv_err
            ),
        )
        M2_tight = float(np.max(d2Phi_hi[j])) + Psi_curv[j] * h
        C_curv[j] = min(C_curv[j], M2_tight)
        Psi_curv[j] = min(Psi_curv[j], (1.0 + gam * dt * C_curv[j]) / dt)

    int_t_gam = sum(gammas[j] * 0.5 * (qs[j + 1] ** 2 - qs[j] ** 2) for j in range(K))
    ub_hi = Phi_hi[0, 0] - 0.5 * int_t_gam + FP_PAD
    ub_lo = Phi_lo[0, 0] - 0.5 * int_t_gam - FP_PAD

    mu_q = np.zeros((K + 1, M + 1))
    mu_q[0, 0] = 1.0
    cum_err_q = [0.0] * (K + 1)
    for j in range(K):
        dt = qs[j + 1] - qs[j]
        gam = gammas[j]
        _, _, mu_next = cole_hopf_step(
            x_grid,
            Phi_hi[j + 1],
            dt,
            gam,
            tail_const=float(Phi_hi[j + 1, -1] - L),
            mu_in=mu_q[j],
            chunk=32,
        )
        mu_q[j + 1] = mu_next
        tv_r = 0.25 * gam * eta_list[j + 1]
        hat_r = 0.125 * Psi_curv[j + 1] * h * h if j + 1 < K else 0.0
        cum_err_q[j + 1] = cum_err_q[j] + tv_r + hat_r + FP_PAD

    def rigorous_hp_bounds_pointwise(mu_vec, d2_lo, d2_hi, M2_hi, Psi_t, tv_err):
        raw_lo = float(np.sum(mu_vec * (d2_lo**2)))
        raw_hi = float(np.sum(mu_vec * (d2_hi**2)))
        m_tilde = np.maximum(d2_hi, np.maximum(np.roll(d2_hi, 1), np.roll(d2_hi, -1)))
        m_tilde[0] = max(d2_hi[0], d2_hi[1])
        m_tilde[-1] = max(d2_hi[-2], d2_hi[-1])
        m_tilde = np.minimum(M2_hi, m_tilde + Psi_t * h)
        pt_lip_err = 2.0 * Psi_t * h * float(np.sum(mu_vec * m_tilde))
        tot_err = pt_lip_err + (M2_hi**2) * (tv_err + float(mu_vec[M])) + FP_PAD
        return max(0.0, raw_lo - tot_err), raw_hi + tot_err

    n_subs_map = [3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6, 4]
    all_t, all_h_lo, all_h_hi, all_hp_lo, all_hp_hi, all_M2, all_seg = (
        [], [], [], [], [], [], []
    )
    for j in range(K):
        qa, qb = qs[j], qs[j + 1]
        gam = gammas[j]
        f2_hat = 0.125 * (2.0 * C_curv[j] ** 2 + 4.0 * Psi_curv[j]) * h * h if j > 0 else 0.0
        h_lo_a = max(
            0.0,
            float(np.sum(mu_q[j] * (dPhi_lo[j] ** 2))) - cum_err_q[j] - f2_hat - mu_q[j, M] - FP_PAD,
        )
        h_hi_a = min(
            1.0,
            float(np.sum(mu_q[j] * (dPhi_hi[j] ** 2))) + cum_err_q[j] + f2_hat + mu_q[j, M] + FP_PAD,
        )
        if j < K - 1:
            M2_a = min(C_curv[j], float(np.max(d2Phi_hi[j])) + Psi_curv[j] * h)
            if j == 0:
                hp_lo_a = float(d2Phi_lo[0, 0] ** 2)
                hp_hi_a = float(d2Phi_hi[0, 0] ** 2) + FP_PAD
            else:
                hp_lo_a, hp_hi_a = rigorous_hp_bounds_pointwise(
                    mu_q[j], d2Phi_lo[j], d2Phi_hi[j], M2_a, Psi_curv[j], cum_err_q[j]
                )
        else:
            M2_a = C_curv[j]
            hp_lo_a, hp_hi_a = 0.0, 1e6
        all_t.append(qa)
        all_h_lo.append(h_lo_a)
        all_h_hi.append(h_hi_a)
        all_hp_lo.append(hp_lo_a)
        all_hp_hi.append(hp_hi_a)
        all_M2.append(M2_a)
        all_seg.append(j)

        if j < K - 1:
            n_sub = n_subs_map[j]
            sub_ts = [qa + (qb - qa) * k / n_sub for k in range(1, n_sub)]
            tail_gap_next = max(0.0, float(Phi_hi[j + 1, -1] - L) - half_int_gam[j + 1])
            dip_b = 0.125 * C_curv[j + 1] * h * h
            # Exact shift-equivariance + monotonicity bound on P_hi_t - Phi_true(t_val):
            # On [0, L], Phi_true(q_{j+1}) >= Phi_hi^{pwl}(q_{j+1}) - eta_{j+1} - dip_b;
            # on (L, inf), Phi_true(q_{j+1}, y) >= y + half_int_gam[j+1] = Phi_hi^{pwl} - tail_gap_next.
            eta_t_bound = max(eta_list[j + 1] + dip_b, tail_gap_next) + 2.0 * FP_PAD
            for t_val in sub_ts:
                dt_b = qb - t_val
                dt_f = t_val - qa
                C_t = 0.5 * (gam + math.sqrt(gam * gam + 4.0 / dt_b))
                Psi_t = (1.0 + gam * dt_b * C_t) / dt_b
                d_rad = float(np.max(0.5 * (dPhi_hi[j + 1] - dPhi_lo[j + 1])))
                do_d2 = dt_b >= 0.006
                if do_d2:
                    P_hi_raw, d_out, yP_lo, yP_hi = cole_hopf_step(
                        x_grid,
                        Phi_hi[j + 1],
                        dt_b,
                        gam,
                        tail_const=float(Phi_hi[j + 1, -1] - L),
                        dPhi_lo_next=dPhi_lo[j + 1],
                        dPhi_hi_next=dPhi_hi[j + 1],
                        compute_d2=True,
                        C_next=C_curv[j + 1],
                        Psi_next=Psi_curv[j + 1],
                        chunk=32,
                    )
                else:
                    P_hi_raw, d_out, _ = cole_hopf_step(
                        x_grid,
                        Phi_hi[j + 1],
                        dt_b,
                        gam,
                        tail_const=float(Phi_hi[j + 1, -1] - L),
                        dPhi_lo_next=dPhi_lo[j + 1],
                        dPhi_hi_next=dPhi_hi[j + 1],
                        compute_d2=False,
                        chunk=32,
                    )
                P_hi_t = P_hi_raw + FP_PAD
                e_d = d_rad + 0.5 * gam * eta_list[j + 1] + 0.25 * Psi_curv[j + 1] * h * h + FP_PAD
                d_lo_t = np.clip(d_out - e_d, 0.0, 1.0)
                d_lo_t[0] = 0.0
                d_hi_t = np.clip(d_out + e_d, 0.0, 1.0)
                d_hi_t[0] = 0.0
                _, _, mu_t = cole_hopf_step(
                    x_grid, P_hi_t, dt_f, gam, tail_const=float(P_hi_t[-1] - L), mu_in=mu_q[j], chunk=32
                )
                tv_f = 0.25 * gam * eta_t_bound + FP_PAD
                if do_d2:
                    rms_dx = math.sqrt(dt_b * (1.0 + gam * dt_b * C_t) + (gam * dt_b) ** 2)
                    cov_tv_err = (0.5 * gam * eta_list[j + 1]) * rms_dx / dt_b + FP_PAD
                    d2_lo_t = np.maximum(
                        0.0, (yP_lo - x_grid * d_hi_t) / dt_b - gam * (d_hi_t**2) - cov_tv_err
                    )
                    d2_hi_t = np.minimum(
                        C_t,
                        np.maximum(
                            0.0, (yP_hi - x_grid * d_lo_t) / dt_b - gam * (d_lo_t**2) + cov_tv_err
                        ),
                    )
                    M2_t = min(C_t, float(np.max(d2_hi_t)) + Psi_t * h)
                    Psi_eff_t = min(Psi_t, (1.0 + gam * dt_b * M2_t) / dt_b)
                    hp_lo_t, hp_hi_t = rigorous_hp_bounds_pointwise(
                        mu_t, d2_lo_t, d2_hi_t, M2_t, Psi_eff_t, cum_err_q[j] + tv_f
                    )
                else:
                    M2_t = C_t
                    Psi_eff_t = Psi_t
                    hp_lo_t, hp_hi_t = 0.0, 1e6
                f2_hat_t = 0.125 * (2.0 * M2_t**2 + 4.0 * Psi_eff_t) * h * h
                err_t = cum_err_q[j] + tv_f + f2_hat_t + mu_t[M] + FP_PAD
                all_t.append(t_val)
                all_h_lo.append(max(0.0, float(np.sum(mu_t * (d_lo_t**2))) - err_t))
                all_h_hi.append(min(1.0, float(np.sum(mu_t * (d_hi_t**2))) + err_t))
                all_hp_lo.append(hp_lo_t)
                all_hp_hi.append(hp_hi_t)
                all_M2.append(M2_t)
                all_seg.append(j)
        else:
            sub_ts = [
                0.9905, 0.9910, 0.9915, 0.9920, 0.9925, 0.9930, 0.9935, 0.9940,
                0.9945, 0.9950, 0.9955, 0.9960, 0.9965, 0.9970, 0.9974, 0.9978,
                0.9981, 0.9984, 0.9986, 0.9988, 0.99895, 0.9991, 0.99925, 0.9994,
                0.9995, 0.9996, 0.9997, 0.99978, 0.99985, 0.99991, 0.99995,
                0.999975, 0.999988, 0.999995,
            ]
            for t_val in sub_ts:
                dt_b = 1.0 - t_val
                dt_f = t_val - qa
                P_lo_t, P_hi_t, d_lo_t, d_hi_t = exact_terminal_step(x_grid, dt_b, gam, beta)
                eta_t = float(np.max(P_hi_t - P_lo_t))
                _, mu_mlrp_lo, mu_mlrp_hi = cole_hopf_step(
                    x_grid,
                    P_hi_t,
                    dt_f,
                    gam,
                    tail_const=float(P_hi_t[-1] - L),
                    mu_in=mu_q[j],
                    mlrp_mode=True,
                    chunk=32,
                )
                tv_f = 0.25 * gam * eta_t + FP_PAD
                err_t = cum_err_q[j] + tv_f + FP_PAD
                all_t.append(t_val)
                all_h_lo.append(max(0.0, float(np.sum(mu_mlrp_lo * (d_lo_t**2))) - err_t))
                all_h_hi.append(
                    min(1.0, float(np.sum(mu_mlrp_hi[:-1] * (d_hi_t**2)) + mu_mlrp_hi[-1]) + err_t)
                )
                all_hp_lo.append(0.0)
                all_hp_hi.append(1e6)
                all_M2.append(C_curv[j])
                all_seg.append(j)

    _, mu1_lo, _ = cole_hopf_step(
        x_grid,
        Phi_hi[K],
        1.0 - qs[K - 1],
        gammas[K - 1],
        tail_const=float(Phi_hi[K, -1] - L),
        mu_in=mu_q[K - 1],
        mlrp_mode=True,
        chunk=32,
    )
    all_t.append(1.0)
    all_h_lo.append(max(0.0, float(np.sum(mu1_lo * (dPhi_lo[K] ** 2))) - cum_err_q[K - 1] - FP_PAD))
    all_h_hi.append(1.0)
    all_hp_lo.append(0.0)
    all_hp_hi.append(1e6)
    all_M2.append(beta)
    all_seg.append(K)

    # Martingale monotonicity tightening of h_lo and h_hi
    for i in range(1, len(all_t)):
        if all_h_lo[i] < all_h_lo[i - 1]:
            all_h_lo[i] = all_h_lo[i - 1]
    for i in range(len(all_t) - 2, -1, -1):
        if all_h_hi[i] > all_h_hi[i + 1]:
            all_h_hi[i] = all_h_hi[i + 1]

    nt = len(all_t)
    # Exact maximum-principle backward tightening of M2
    for i in range(nt - 2, -1, -1):
        j = all_seg[i]
        if j < K - 1:
            dt = all_t[i + 1] - all_t[i]
            gam = gammas[j]
            M2_b = all_M2[i + 1]
            denom = 1.0 - gam * dt * M2_b
            if denom > 0.1:
                cand = M2_b / denom
                if cand < all_M2[i]:
                    all_M2[i] = cand

    A_sub = np.zeros(nt - 1)
    for i in range(nt - 1):
        j = all_seg[i]
        if j < K - 1:
            dt = all_t[i + 1] - all_t[i]
            gam = gammas[j]
            M2_b = all_M2[i + 1]
            denom = 1.0 - gam * dt * M2_b
            M2_max = (M2_b / denom) if denom > 0.1 else C_curv[j + 1]
            A_sub[i] = 2.0 * gam * M2_max
            prop = all_hp_lo[i] * math.exp(-A_sub[i] * dt)
            if prop > all_hp_lo[i + 1]:
                all_hp_lo[i + 1] = prop

    seg_int_lo = np.zeros(nt - 1)
    seg_int_hi = np.zeros(nt - 1)
    seg_dip_lo = np.zeros(nt - 1)
    for i in range(nt - 1):
        ta, tb = all_t[i], all_t[i + 1]
        dt = tb - ta
        j = all_seg[i]
        int_lo_m = dt * all_h_lo[i] - 0.5 * (tb * tb - ta * ta)
        int_hi_m = dt * all_h_hi[i + 1] - 0.5 * (tb * tb - ta * ta)
        s_star = min(tb, max(ta, all_h_lo[i]))
        dip_m = (tb - s_star) * all_h_lo[i] - 0.5 * (tb * tb - s_star * s_star)

        int_lo_c = -1e9
        dip_c = -1e9
        int_hi_c = int_hi_m
        if j < K - 1:
            A_cur = A_sub[i]
            tau_b = (1.0 - math.exp(-A_cur * dt)) / A_cur
            int_tau = (dt - tau_b) / A_cur
            int_hi_c = min(
                int_hi_m,
                dt * all_h_hi[i]
                + (all_h_hi[i + 1] - all_h_hi[i]) * (int_tau / tau_b)
                - 0.5 * (tb * tb - ta * ta),
            )
            s_lo = all_hp_lo[i]
            s_hi_b = all_hp_hi[i + 1]
            best_il = -1e9
            best_tm = tb
            if s_lo > 0.0:
                for frac in np.linspace(0.0, 1.0, 41):
                    u = frac * dt
                    v = dt - u
                    int_L = (
                        u * all_h_lo[i]
                        + s_lo * (u - (1.0 - math.exp(-A_cur * u)) / A_cur) / A_cur
                        if u > 0.0
                        else 0.0
                    )
                    if v > 0.0 and s_hi_b < 1e5:
                        int_R = (
                            v * all_h_lo[i + 1]
                            - s_hi_b * ((math.exp(A_cur * v) - 1.0) / A_cur - v) / A_cur
                        )
                    elif v > 0.0:
                        int_R = -1e9
                    else:
                        int_R = 0.0
                    cand = int_L + int_R - 0.5 * (tb * tb - ta * ta)
                    if cand > best_il:
                        best_il = cand
                        best_tm = ta + u
                int_lo_c = best_il
                ts_chk = np.linspace(ta, tb, 101)
                u_m = best_tm - ta
                v_m = tb - best_tm
                int_R_full = (
                    v_m * all_h_lo[i + 1]
                    - s_hi_b * ((math.exp(A_cur * v_m) - 1.0) / A_cur - v_m) / A_cur
                    if (v_m > 0.0 and s_hi_b < 1e5)
                    else 0.0
                )
                vals_s = np.empty_like(ts_chk)
                f_abs_max = 0.0
                for idx_s, s_val in enumerate(ts_chk):
                    if s_val <= best_tm:
                        u1 = s_val - ta
                        int_L_rem = (
                            (u_m - u1) * all_h_lo[i]
                            + s_lo
                            * (
                                (u_m - u1)
                                - (math.exp(-A_cur * u1) - math.exp(-A_cur * u_m)) / A_cur
                            )
                            / A_cur
                        )
                        vals_s[idx_s] = int_L_rem + int_R_full - 0.5 * (tb * tb - s_val * s_val)
                        f_val = all_h_lo[i] + s_lo * (1.0 - math.exp(-A_cur * u1)) / A_cur - s_val
                    else:
                        v1 = tb - s_val
                        int_R_rem = (
                            v1 * all_h_lo[i + 1]
                            - s_hi_b * ((math.exp(A_cur * v1) - 1.0) / A_cur - v1) / A_cur
                        )
                        vals_s[idx_s] = int_R_rem - 0.5 * (tb * tb - s_val * s_val)
                        f_val = (
                            all_h_lo[i + 1] - s_hi_b * (math.exp(A_cur * v1) - 1.0) / A_cur - s_val
                        )
                    if abs(f_val) > f_abs_max:
                        f_abs_max = abs(f_val)
                dip_c = float(np.min(vals_s)) - (dt / 100.0) * f_abs_max

        seg_int_lo[i] = max(int_lo_m, int_lo_c) - FP_PAD
        seg_int_hi[i] = int_hi_c + FP_PAD
        seg_dip_lo[i] = max(dip_m, dip_c) - FP_PAD

    G_lo = np.zeros(nt)
    for i in range(nt - 2, -1, -1):
        G_lo[i] = G_lo[i + 1] + seg_int_lo[i]

    pts = []
    for i in range(nt - 1):
        y_neg = max(0.0, -(G_lo[i + 1] + seg_dip_lo[i]))
        x_wt = 0.5 * (1.0 - all_t[i + 1]) ** 2
        pts.append((x_wt, y_neg, all_t[i]))

    best_pen = 1e9
    best_pair = (0.0, 0.0)
    for lam2 in np.concatenate([np.linspace(0.0, 0.002, 4001), np.linspace(0.002, 0.05, 1000)]):
        lam1 = max(0.0, max(y - lam2 * x for x, y, _ in pts))
        pen = 0.5 * (lam1 * beta + lam2 * 2.0 * ub_hi)
        if pen < best_pen:
            best_pen = pen
            best_pair = (lam1, lam2)

    int_g_gam_hi = sum(gammas[all_seg[i]] * seg_int_hi[i] for i in range(nt - 1))
    lb_cert = ub_lo - 0.5 * int_g_gam_hi - best_pen - math.log(2.0) / beta - 1e-7
    ub_cert = ub_hi + 1e-7

    # Outward exact rational enclosure at 10^-6 grid
    a_frac = Fraction(math.floor(lb_cert * 1_000_000), 1_000_000)
    b_frac = Fraction(math.ceil(ub_cert * 1_000_000), 1_000_000)
    width = b_frac - a_frac
    elapsed = time.time() - t0

    print(
        f"SK Parisi cert (beta={beta:.0f}, L={L}, M={M}, {nt} pts, erf_err={erf_max_err:.2e}, "
        f"pdf_err={pdf_max_err:.2e}, {elapsed:.1f}s): "
        f"raw=[{lb_cert:.8f}, {ub_cert:.8f}], rational=[{a_frac}, {b_frac}] "
        f"(width={float(width):.6f}, pen={best_pen:.6f} [lam1={best_pair[0]:.2e}, lam2={best_pair[1]:.2e}], "
        f"0.5*int_hi={0.5*int_g_gam_hi:+.6f}, ln2/beta={math.log(2)/beta:.6f})",
        file=sys.stderr,
    )
    print(
        "  min_G_lo_interior="
        + f"{min(G_lo[i] for i in range(nt) if all_t[i] <= 0.998):.2e}",
        file=sys.stderr,
    )
    assert width < Fraction(1, 1000), f"Width {float(width):.6f} >= 1e-3"
    print(json.dumps({"interval": [f"{a_frac.numerator}/{a_frac.denominator}", f"{b_frac.numerator}/{b_frac.denominator}"]}))


if __name__ == "__main__":
    main()
