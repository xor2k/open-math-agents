#!/usr/bin/env python3
"""
Rigorous computer-assisted proof of permanent collision-free escape (chi = 1)
in Burrau's Pythagorean three-body problem.

Self-contained verified ODE integrator + analytic escape/no-collision theorem:
  - Exact 128-bit outward-rounded Python bigint fixed-point center trajectory (scale 2^128)
    using order-18 Taylor integration of the 9D autonomous piecewise Levi-Civita ODE.
  - Rigorous IEEE-754 outward-rounded float64 interval arithmetic (math.nextafter /
    np.nextafter, zero libm transcendentals: only +, -, *, /, sqrt) for Picard rough
    enclosures, Taylor remainders, order-9 variational matrices, Lohner-QR coordinate
    frames, and exact pair-switching Jacobians.
  - Strict collision-freedom (|q_i - q_j| > 0 for all i != j) certified on every
    regularized step over [0, T], followed by an elementary energy + radial-acceleration
    + tidal-torque theorem certifying permanent escape |R(t)| -> inf, bounded binary
    |r(t)| < a, and |L_bin(t)| >= L_min > 0 (zero collisions) for all t >= T.
"""
import json
import math
import sys
import time
import numpy as np

# ==============================================================================
# 1. Exact 128-bit Bigint Outward-Rounded Interval Arithmetic (scale 2^B)
# ==============================================================================
B = 128
ONE = 1 << B
MASSES = (3, 4, 5)
NINF = -math.inf
INF = math.inf
nextafter = math.nextafter


def bi_mul(al, ah, bl, bh):
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    lo = p1 if p1 < p2 else p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1 if p1 > p2 else p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return lo >> B, -((-hi) >> B)


def bi_sqr(al, ah):
    if al <= 0 <= ah:
        p1 = al * al
        p2 = ah * ah
        hi = p1 if p1 > p2 else p2
        return 0, -((-hi) >> B)
    p1 = al * al
    p2 = ah * ah
    if p1 <= p2:
        return p1 >> B, -((-p2) >> B)
    return p2 >> B, -((-p1) >> B)


def bi_div(al, ah, bl, bh):
    assert bl > 0 or bh < 0
    lo = None
    hi = None
    for a in (al, ah):
        num = a << B
        for b in (bl, bh):
            if b > 0:
                q, rem = divmod(num, b)
            else:
                q, rem = divmod(-num, -b)
            qh = q if rem == 0 else q + 1
            if lo is None or q < lo:
                lo = q
            if hi is None or qh > hi:
                hi = qh
    return lo, hi


def bi_sqrt(al, ah):
    assert al >= 0
    aB_l = al << B
    aB_h = ah << B
    sl = math.isqrt(aB_l)
    sh = math.isqrt(aB_h)
    if sh * sh < aB_h:
        sh += 1
    return sl, sh


def bi_rat(p, q):
    assert q > 0
    num = p << B
    lo, rem = divmod(num, q)
    return lo, lo if rem == 0 else lo + 1


def bi_div_int(al, ah, k):
    assert k > 0
    return al // k, -((-ah) // k)


def bi_to_f64_iv(al, ah):
    # Python int / int is IEEE-754 correctly rounded (<= 0.5 ULP); nextafter moves 1 full ULP outward.
    return nextafter(al / ONE, NINF), nextafter(ah / ONE, INF)


# ==============================================================================
# 2. Scalar Float64 Outward-Rounded Interval Arithmetic (pure Python floats)
# ==============================================================================
def s_add(a, b):
    return nextafter(a[0] + b[0], NINF), nextafter(a[1] + b[1], INF)


def s_sub(a, b):
    return nextafter(a[0] - b[1], NINF), nextafter(a[1] - b[0], INF)


def s_neg(a):
    return -a[1], -a[0]


def s_mul(a, b):
    al, ah = a
    bl, bh = b
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    lo = p1 if p1 < p2 else p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1 if p1 > p2 else p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return nextafter(lo, NINF), nextafter(hi, INF)


def s_scale(a, c):
    if c >= 0.0:
        return nextafter(a[0] * c, NINF), nextafter(a[1] * c, INF)
    return nextafter(a[1] * c, NINF), nextafter(a[0] * c, INF)


def s_sqr(a):
    al, ah = a
    p1 = al * al
    p2 = ah * ah
    if al <= 0.0 <= ah:
        return 0.0, nextafter(p1 if p1 > p2 else p2, INF)
    if p1 <= p2:
        return nextafter(p1, NINF), nextafter(p2, INF)
    return nextafter(p2, NINF), nextafter(p1, INF)


def s_div(a, b):
    bl, bh = b
    assert bl > 0.0 or bh < 0.0
    return s_mul(a, (nextafter(1.0 / bh, NINF), nextafter(1.0 / bl, INF)))


def s_sqrt(a):
    assert a[0] >= 0.0
    lo = 0.0 if a[0] == 0.0 else nextafter(math.sqrt(a[0]), NINF)
    return lo, nextafter(math.sqrt(a[1]), INF)


# ==============================================================================
# 3. Vectorized Float64 Outward-Rounded Interval Ops on raw (lo, hi) ndarrays
# ==============================================================================
def dn(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


def v_add(a, b):
    return dn(a[0] + b[0]), up(a[1] + b[1])


def v_sub(a, b):
    return dn(a[0] - b[1]), up(a[1] - b[0])


def v_smul(s, v):
    sl, sh = s
    vl, vh = v
    p1 = sl * vl
    p2 = sl * vh
    p3 = sh * vl
    p4 = sh * vh
    return (
        dn(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))),
        up(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))),
    )


def v_cscale(c, v):
    if c >= 0.0:
        return dn(c * v[0]), up(c * v[1])
    return dn(c * v[1]), up(c * v[0])


def v_sdiv(v, s):
    sl, sh = s
    assert sl > 0.0 or sh < 0.0
    return v_smul((nextafter(1.0 / sh, NINF), nextafter(1.0 / sl, INF)), v)


def iv_matmul(A, B_m):
    """Rigorous outward-rounded matrix multiplication A @ B for inner dim <= 9."""
    Al, Ah = A
    Bl, Bh = B_m
    Am = 0.5 * (Al + Ah)
    # Exact enclosure: Am - Ar <= Al and Ah <= Am + Ar even when 0.5*(Al+Ah) rounds by 0.5 ULP.
    Ar = np.maximum(up(Ah - Am), up(Am - Al))
    Bm = 0.5 * (Bl + Bh)
    Br = np.maximum(up(Bh - Bm), up(Bm - Bl))
    C_mid = Am @ Bm
    abs_Am = np.abs(Am)
    abs_Bm = np.abs(Bm)
    # Higham inner-product bound for n <= 9: gamma_9 < 10 * 2^-53; use 16 * 2^-52 + subnormal floor.
    eps_fac = 16.0 * (2.0 ** -52)
    err_rnd = up(eps_fac * up(abs_Am @ abs_Bm))
    # Multiply radius sum by (1 + 1e-13) to absorb all float64 rounding in the radius arithmetic + 1e-305 subnormal floor.
    tot_rad = up(up(1.0 + 1e-13) * (abs_Am @ Br + Ar @ (abs_Bm + Br) + err_rnd) + 1e-305)
    return dn(C_mid - tot_rad), up(C_mid + tot_rad)


def iv_inv_near_orth(Q):
    """Rigorous interval enclosure of Q^{-1} via Neumann series for near-orthogonal 9x9 Q."""
    Qt = Q.T
    Prod = iv_matmul((Qt, Qt), (Q, Q))
    I9 = np.eye(Q.shape[0])
    E = (dn(I9 - Prod[1]), up(I9 - Prod[0]))
    e_abs = np.maximum(np.abs(E[0]), np.abs(E[1]))
    e_inf = float(up(np.max(np.sum(e_abs, axis=1)) * (1.0 + 1e-13)))
    assert e_inf < 1e-5, f"Q not near-orthogonal: e_inf={e_inf}"
    qt_inf = float(up(np.max(np.sum(np.abs(Qt), axis=1)) * (1.0 + 1e-13)))
    rem_rad = up(up(e_inf * e_inf) / dn(1.0 - e_inf) * qt_inf)
    EQt = iv_matmul(E, (Qt, Qt))
    bl = dn(Qt + EQt[0])
    bh = up(Qt + EQt[1])
    return dn(bl - rem_rad), up(bh + rem_rad)


# ==============================================================================
# 4. Pair Parameters
# ==============================================================================
def pair_params(pair):
    a, b = pair
    c = 3 - a - b
    ma, mb, mc = MASSES[a], MASSES[b], MASSES[c]
    mab = ma + mb
    fa_bi = bi_rat(mb, mab)
    fb_bi = bi_rat(ma, mab)
    cRa_bi = bi_rat(-12 * ma, mab)
    cRb_bi = bi_rat(-12 * mb, mab)
    return (
        a, b, c, ma, mb, mc, mab,
        fa_bi, fb_bi, cRa_bi, cRb_bi,
        bi_to_f64_iv(*fa_bi), bi_to_f64_iv(*fb_bi),
        bi_to_f64_iv(*cRa_bi), bi_to_f64_iv(*cRb_bi),
    )


# ==============================================================================
# 5. Fast Scalar RHS & Taylor + Vectorized Variational Taylor
# ==============================================================================
def lc_rhs_fast(Y_lo, Y_hi, pp):
    _, _, _, _, _, mc, _, _, _, _, _, fa, fb, cRa, cRb = pp
    u1 = (float(Y_lo[0]), float(Y_hi[0]))
    u2 = (float(Y_lo[1]), float(Y_hi[1]))
    w1 = (float(Y_lo[2]), float(Y_hi[2]))
    w2 = (float(Y_lo[3]), float(Y_hi[3]))
    Rx = (float(Y_lo[4]), float(Y_hi[4]))
    Ry = (float(Y_lo[5]), float(Y_hi[5]))
    Vx = (float(Y_lo[6]), float(Y_hi[6]))
    Vy = (float(Y_lo[7]), float(Y_hi[7]))
    hb = (float(Y_lo[8]), float(Y_hi[8]))

    u1s = s_sqr(u1)
    u2s = s_sqr(u2)
    rn = s_add(u1s, u2s)
    rx = s_sub(u1s, u2s)
    ry = s_scale(s_mul(u1, u2), 2.0)
    dax = s_add(Rx, s_mul(fa, rx))
    day = s_add(Ry, s_mul(fa, ry))
    dbx = s_sub(Rx, s_mul(fb, rx))
    dby = s_sub(Ry, s_mul(fb, ry))
    sa = s_add(s_sqr(dax), s_sqr(day))
    sb = s_add(s_sqr(dbx), s_sqr(dby))
    if sa[0] <= 0.0 or sb[0] <= 0.0:
        return None
    pa = s_div((1.0, 1.0), s_mul(sa, s_sqrt(sa)))
    pb = s_div((1.0, 1.0), s_mul(sb, s_sqrt(sb)))
    gax = s_mul(dax, pa)
    gay = s_mul(day, pa)
    gbx = s_mul(dbx, pb)
    gby = s_mul(dby, pb)
    mc_f = float(mc)
    Fpx = s_scale(s_sub(gbx, gax), mc_f)
    Fpy = s_scale(s_sub(gby, gay), mc_f)
    aRx = s_add(s_mul(cRa, gax), s_mul(cRb, gbx))
    aRy = s_add(s_mul(cRa, gay), s_mul(cRb, gby))

    LTF1 = s_add(s_mul(u1, Fpx), s_mul(u2, Fpy))
    LTF2 = s_sub(s_mul(u1, Fpy), s_mul(u2, Fpx))
    Lwx = s_sub(s_mul(u1, w1), s_mul(u2, w2))
    Lwy = s_add(s_mul(u2, w1), s_mul(u1, w2))

    dw1 = s_scale(s_add(s_mul(hb, u1), s_mul(rn, LTF1)), 0.5)
    dw2 = s_scale(s_add(s_mul(hb, u2), s_mul(rn, LTF2)), 0.5)
    dRx = s_mul(rn, Vx)
    dRy = s_mul(rn, Vy)
    dVx = s_mul(rn, aRx)
    dVy = s_mul(rn, aRy)
    dhb = s_scale(s_add(s_mul(Lwx, Fpx), s_mul(Lwy, Fpy)), 2.0)
    comps = (w1, w2, dw1, dw2, dRx, dRy, dVx, dVy, dhb)
    return np.array([c[0] for c in comps]), np.array([c[1] for c in comps])


def taylor_scalar_fast(S_lo, S_hi, order, pp):
    _, _, _, _, _, mc, _, _, _, _, _, fa, fb, cRa, cRb = pp
    mc_f = float(mc)
    z = (0.0, 0.0)
    u1 = [z] * (order + 1)
    u2 = [z] * (order + 1)
    w1 = [z] * (order + 1)
    w2 = [z] * (order + 1)
    Rx = [z] * (order + 1)
    Ry = [z] * (order + 1)
    Vx = [z] * (order + 1)
    Vy = [z] * (order + 1)
    hb = [z] * (order + 1)
    u1[0] = (float(S_lo[0]), float(S_hi[0]))
    u2[0] = (float(S_lo[1]), float(S_hi[1]))
    w1[0] = (float(S_lo[2]), float(S_hi[2]))
    w2[0] = (float(S_lo[3]), float(S_hi[3]))
    u1[1] = w1[0]
    u2[1] = w2[0]
    Rx[0] = (float(S_lo[4]), float(S_hi[4]))
    Ry[0] = (float(S_lo[5]), float(S_hi[5]))
    Vx[0] = (float(S_lo[6]), float(S_hi[6]))
    Vy[0] = (float(S_lo[7]), float(S_hi[7]))
    hb[0] = (float(S_lo[8]), float(S_hi[8]))

    rn = [z] * order
    rx = [z] * order
    ry = [z] * order
    dax = [z] * order
    day = [z] * order
    dbx = [z] * order
    dby = [z] * order
    sa = [z] * order
    sb = [z] * order
    pa = [z] * order
    pb = [z] * order
    Fpx = [z] * order
    Fpy = [z] * order
    aRx = [z] * order
    aRy = [z] * order
    Lwx = [z] * order
    Lwy = [z] * order
    LTF1 = [z] * order
    LTF2 = [z] * order

    for k in range(order):
        srn = z
        srx = z
        sry = z
        for j in range(k + 1):
            kj = k - j
            a1 = s_mul(u1[j], u1[kj])
            a2 = s_mul(u2[j], u2[kj])
            srn = s_add(srn, s_add(a1, a2))
            srx = s_add(srx, s_sub(a1, a2))
            sry = s_add(sry, s_scale(s_mul(u1[j], u2[kj]), 2.0))
        rn[k], rx[k], ry[k] = srn, srx, sry

        inv_k1 = s_div((1.0, 1.0), (float(k + 1), float(k + 1)))
        sRx = z
        sRy = z
        for j in range(k + 1):
            kj = k - j
            sRx = s_add(sRx, s_mul(rn[j], Vx[kj]))
            sRy = s_add(sRy, s_mul(rn[j], Vy[kj]))
        Rx[k + 1] = s_mul(sRx, inv_k1)
        Ry[k + 1] = s_mul(sRy, inv_k1)

        dax[k] = s_add(Rx[k], s_mul(fa, rx[k]))
        day[k] = s_add(Ry[k], s_mul(fa, ry[k]))
        dbx[k] = s_sub(Rx[k], s_mul(fb, rx[k]))
        dby[k] = s_sub(Ry[k], s_mul(fb, ry[k]))
        ssa = z
        ssb = z
        for j in range(k + 1):
            kj = k - j
            ssa = s_add(ssa, s_add(s_mul(dax[j], dax[kj]), s_mul(day[j], day[kj])))
            ssb = s_add(ssb, s_add(s_mul(dbx[j], dbx[kj]), s_mul(dby[j], dby[kj])))
        sa[k], sb[k] = ssa, ssb

        if k == 0:
            pa[0] = s_div((1.0, 1.0), s_mul(sa[0], s_sqrt(sa[0])))
            pb[0] = s_div((1.0, 1.0), s_mul(sb[0], s_sqrt(sb[0])))
        else:
            ba = z
            bb = z
            for j in range(1, k + 1):
                fac = -(k + 0.5 * j)
                ba = s_add(ba, s_scale(s_mul(sa[j], pa[k - j]), fac))
                bb = s_add(bb, s_scale(s_mul(sb[j], pb[k - j]), fac))
            pa[k] = s_div(ba, s_scale(sa[0], float(k)))
            pb[k] = s_div(bb, s_scale(sb[0], float(k)))

        gax = z
        gay = z
        gbx = z
        gby = z
        for j in range(k + 1):
            kj = k - j
            gax = s_add(gax, s_mul(dax[j], pa[kj]))
            gay = s_add(gay, s_mul(day[j], pa[kj]))
            gbx = s_add(gbx, s_mul(dbx[j], pb[kj]))
            gby = s_add(gby, s_mul(dby[j], pb[kj]))
        Fpx[k] = s_scale(s_sub(gbx, gax), mc_f)
        Fpy[k] = s_scale(s_sub(gby, gay), mc_f)
        aRx[k] = s_add(s_mul(cRa, gax), s_mul(cRb, gbx))
        aRy[k] = s_add(s_mul(cRa, gay), s_mul(cRb, gby))

        sVx = z
        sVy = z
        for j in range(k + 1):
            kj = k - j
            sVx = s_add(sVx, s_mul(rn[j], aRx[kj]))
            sVy = s_add(sVy, s_mul(rn[j], aRy[kj]))
        Vx[k + 1] = s_mul(sVx, inv_k1)
        Vy[k + 1] = s_mul(sVy, inv_k1)

        sLwx = z
        sLwy = z
        slt1 = z
        slt2 = z
        for j in range(k + 1):
            kj = k - j
            sLwx = s_add(sLwx, s_sub(s_mul(u1[j], w1[kj]), s_mul(u2[j], w2[kj])))
            sLwy = s_add(sLwy, s_add(s_mul(u2[j], w1[kj]), s_mul(u1[j], w2[kj])))
            slt1 = s_add(slt1, s_add(s_mul(u1[j], Fpx[kj]), s_mul(u2[j], Fpy[kj])))
            slt2 = s_add(slt2, s_sub(s_mul(u1[j], Fpy[kj]), s_mul(u2[j], Fpx[kj])))
        Lwx[k], Lwy[k] = sLwx, sLwy
        LTF1[k], LTF2[k] = slt1, slt2

        shb = z
        for j in range(k + 1):
            kj = k - j
            shb = s_add(shb, s_add(s_mul(Lwx[j], Fpx[kj]), s_mul(Lwy[j], Fpy[kj])))
        hb[k + 1] = s_mul(s_scale(shb, 2.0), inv_k1)

        su1 = z
        su2 = z
        for j in range(k + 1):
            kj = k - j
            su1 = s_add(su1, s_add(s_mul(hb[j], u1[kj]), s_mul(rn[j], LTF1[kj])))
            su2 = s_add(su2, s_add(s_mul(hb[j], u2[kj]), s_mul(rn[j], LTF2[kj])))
        f1 = s_scale(inv_k1, 0.5)
        w1[k + 1] = s_mul(su1, f1)
        w2[k + 1] = s_mul(su2, f1)
        if k + 2 <= order:
            inv_k2 = s_div((1.0, 1.0), (float(k + 2), float(k + 2)))
            u1[k + 2] = s_mul(w1[k + 1], inv_k2)
            u2[k + 2] = s_mul(w2[k + 1], inv_k2)

    last_9 = (u1[order], u2[order], w1[order], w2[order], Rx[order], Ry[order], Vx[order], Vy[order], hb[order])
    c_rem = (np.array([c[0] for c in last_9]), np.array([c[1] for c in last_9]))
    c_t_rem = s_div(rn[order - 1], (float(order), float(order)))
    sc = (u1, u2, w1, w2, Rx, Ry, Vx, Vy, hb, rn, rx, ry, dax, day, dbx, dby,
          sa, sb, pa, pb, Fpx, Fpy, aRx, aRy, Lwx, Lwy, LTF1, LTF2)
    return c_rem, c_t_rem, sc


def run_var_taylor_fast(sc, init_V_lo, init_V_hi, order, pp):
    _, _, _, _, _, mc, _, _, _, _, _, fa, fb, cRa, cRb = pp
    mc_f = float(mc)
    (u1, u2, w1, w2, Rx, Ry, Vx, Vy, hb, rn, rx, ry, dax, day, dbx, dby,
     sa, sb, pa, pb, Fpx, Fpy, aRx, aRy, Lwx, Lwy, LTF1, LTF2) = sc

    z9 = (np.zeros(9), np.zeros(9))
    du1 = [None] * (order + 1)
    du2 = [None] * (order + 1)
    dw1 = [None] * (order + 1)
    dw2 = [None] * (order + 1)
    dRx = [None] * (order + 1)
    dRy = [None] * (order + 1)
    dVx = [None] * (order + 1)
    dVy = [None] * (order + 1)
    dhb = [None] * (order + 1)

    du1[0] = (init_V_lo[0], init_V_hi[0])
    du2[0] = (init_V_lo[1], init_V_hi[1])
    dw1[0] = (init_V_lo[2], init_V_hi[2])
    dw2[0] = (init_V_lo[3], init_V_hi[3])
    du1[1] = dw1[0]
    du2[1] = dw2[0]
    dRx[0] = (init_V_lo[4], init_V_hi[4])
    dRy[0] = (init_V_lo[5], init_V_hi[5])
    dVx[0] = (init_V_lo[6], init_V_hi[6])
    dVy[0] = (init_V_lo[7], init_V_hi[7])
    dhb[0] = (init_V_lo[8], init_V_hi[8])

    drn = [None] * order
    drx = [None] * order
    dry = [None] * order
    ddax = [None] * order
    dday = [None] * order
    ddbx = [None] * order
    ddby = [None] * order
    dsa = [None] * order
    dsb = [None] * order
    dpa = [None] * order
    dpb = [None] * order
    dFpx = [None] * order
    dFpy = [None] * order
    daRx = [None] * order
    daRy = [None] * order
    dLwx = [None] * order
    dLwy = [None] * order
    dLTF1 = [None] * order
    dLTF2 = [None] * order

    for k in range(order):
        srn = z9
        srx = z9
        sry = z9
        for j in range(k + 1):
            kj = k - j
            a1 = v_smul(s_scale(u1[kj], 2.0), du1[j])
            a2 = v_smul(s_scale(u2[kj], 2.0), du2[j])
            srn = v_add(srn, v_add(a1, a2))
            srx = v_add(srx, v_sub(a1, a2))
            sry = v_add(sry, v_cscale(2.0, v_add(v_smul(u2[kj], du1[j]), v_smul(u1[j], du2[kj]))))
        drn[k], drx[k], dry[k] = srn, srx, sry

        inv_k1 = s_div((1.0, 1.0), (float(k + 1), float(k + 1)))
        sRx = z9
        sRy = z9
        for j in range(k + 1):
            kj = k - j
            sRx = v_add(sRx, v_add(v_smul(Vx[kj], drn[j]), v_smul(rn[j], dVx[kj])))
            sRy = v_add(sRy, v_add(v_smul(Vy[kj], drn[j]), v_smul(rn[j], dVy[kj])))
        dRx[k + 1] = v_smul(inv_k1, sRx)
        dRy[k + 1] = v_smul(inv_k1, sRy)

        ddax[k] = v_add(dRx[k], v_smul(fa, drx[k]))
        dday[k] = v_add(dRy[k], v_smul(fa, dry[k]))
        ddbx[k] = v_sub(dRx[k], v_smul(fb, drx[k]))
        ddby[k] = v_sub(dRy[k], v_smul(fb, dry[k]))

        ssa = z9
        ssb = z9
        for j in range(k + 1):
            kj = k - j
            ssa = v_add(ssa, v_cscale(2.0, v_add(v_smul(dax[kj], ddax[j]), v_smul(day[kj], dday[j]))))
            ssb = v_add(ssb, v_cscale(2.0, v_add(v_smul(dbx[kj], ddbx[j]), v_smul(dby[kj], ddby[j]))))
        dsa[k], dsb[k] = ssa, ssb

        if k == 0:
            dpa[0] = v_smul(s_div(s_scale(pa[0], -1.5), sa[0]), dsa[0])
            dpb[0] = v_smul(s_div(s_scale(pb[0], -1.5), sb[0]), dsb[0])
        else:
            ba = v_smul(s_scale(pa[k], -float(k)), dsa[0])
            bb = v_smul(s_scale(pb[k], -float(k)), dsb[0])
            for j in range(1, k + 1):
                fac = -(k + 0.5 * j)
                ba = v_add(ba, v_cscale(fac, v_add(v_smul(pa[k - j], dsa[j]), v_smul(sa[j], dpa[k - j]))))
                bb = v_add(bb, v_cscale(fac, v_add(v_smul(pb[k - j], dsb[j]), v_smul(sb[j], dpb[k - j]))))
            dpa[k] = v_sdiv(ba, s_scale(sa[0], float(k)))
            dpb[k] = v_sdiv(bb, s_scale(sb[0], float(k)))

        gax = z9
        gay = z9
        gbx = z9
        gby = z9
        for j in range(k + 1):
            kj = k - j
            gax = v_add(gax, v_add(v_smul(pa[kj], ddax[j]), v_smul(dax[j], dpa[kj])))
            gay = v_add(gay, v_add(v_smul(pa[kj], dday[j]), v_smul(day[j], dpa[kj])))
            gbx = v_add(gbx, v_add(v_smul(pb[kj], ddbx[j]), v_smul(dbx[j], dpb[kj])))
            gby = v_add(gby, v_add(v_smul(pb[kj], ddby[j]), v_smul(dby[j], dpb[kj])))
        dFpx[k] = v_cscale(mc_f, v_sub(gbx, gax))
        dFpy[k] = v_cscale(mc_f, v_sub(gby, gay))
        daRx[k] = v_add(v_smul(cRa, gax), v_smul(cRb, gbx))
        daRy[k] = v_add(v_smul(cRa, gay), v_smul(cRb, gby))

        sVx = z9
        sVy = z9
        for j in range(k + 1):
            kj = k - j
            sVx = v_add(sVx, v_add(v_smul(aRx[kj], drn[j]), v_smul(rn[j], daRx[kj])))
            sVy = v_add(sVy, v_add(v_smul(aRy[kj], drn[j]), v_smul(rn[j], daRy[kj])))
        dVx[k + 1] = v_smul(inv_k1, sVx)
        dVy[k + 1] = v_smul(inv_k1, sVy)

        sLwx = z9
        sLwy = z9
        slt1 = z9
        slt2 = z9
        for j in range(k + 1):
            kj = k - j
            sLwx = v_add(sLwx, v_sub(v_add(v_smul(w1[kj], du1[j]), v_smul(u1[j], dw1[kj])),
                                     v_add(v_smul(w2[kj], du2[j]), v_smul(u2[j], dw2[kj]))))
            sLwy = v_add(sLwy, v_add(v_add(v_smul(w1[kj], du2[j]), v_smul(u2[j], dw1[kj])),
                                     v_add(v_smul(w2[kj], du1[j]), v_smul(u1[j], dw2[kj]))))
            slt1 = v_add(slt1, v_add(v_add(v_smul(Fpx[kj], du1[j]), v_smul(u1[j], dFpx[kj])),
                                     v_add(v_smul(Fpy[kj], du2[j]), v_smul(u2[j], dFpy[kj]))))
            slt2 = v_add(slt2, v_sub(v_add(v_smul(Fpy[kj], du1[j]), v_smul(u1[j], dFpy[kj])),
                                     v_add(v_smul(Fpx[kj], du2[j]), v_smul(u2[j], dFpx[kj]))))
        dLwx[k], dLwy[k] = sLwx, sLwy
        dLTF1[k], dLTF2[k] = slt1, slt2

        shb = z9
        for j in range(k + 1):
            kj = k - j
            shb = v_add(shb, v_add(v_add(v_smul(Fpx[kj], dLwx[j]), v_smul(Lwx[j], dFpx[kj])),
                                   v_add(v_smul(Fpy[kj], dLwy[j]), v_smul(Lwy[j], dFpy[kj]))))
        dhb[k + 1] = v_smul(s_scale(inv_k1, 2.0), shb)

        su1 = z9
        su2 = z9
        for j in range(k + 1):
            kj = k - j
            su1 = v_add(su1, v_add(v_add(v_smul(u1[kj], dhb[j]), v_smul(hb[j], du1[kj])),
                                   v_add(v_smul(LTF1[kj], drn[j]), v_smul(rn[j], dLTF1[kj]))))
            su2 = v_add(su2, v_add(v_add(v_smul(u2[kj], dhb[j]), v_smul(hb[j], du2[kj])),
                                   v_add(v_smul(LTF2[kj], drn[j]), v_smul(rn[j], dLTF2[kj]))))
        f1 = s_scale(inv_k1, 0.5)
        dw1[k + 1] = v_smul(f1, su1)
        dw2[k + 1] = v_smul(f1, su2)
        if k + 2 <= order:
            inv_k2 = s_div((1.0, 1.0), (float(k + 2), float(k + 2)))
            du1[k + 2] = v_smul(inv_k2, dw1[k + 1])
            du2[k + 2] = v_smul(inv_k2, dw2[k + 1])

    return (du1, du2, dw1, dw2, dRx, dRy, dVx, dVy, dhb)


def compute_var_matrix_fast(Y_hull_lo, Y_hull_hi, sc_B, h_f, pp, p_var):
    I9 = np.eye(9)
    _, _, sc_Y = taylor_scalar_fast(Y_hull_lo, Y_hull_hi, p_var, pp)
    var_Y = run_var_taylor_fast(sc_Y, I9, I9, p_var, pp)

    V_lo = np.zeros((9, 9))
    V_hi = np.zeros((9, 9))
    for r_idx in range(9):
        cs = var_Y[r_idx]
        acc = cs[p_var - 1]
        for k in range(p_var - 2, -1, -1):
            acc = v_add(v_cscale(h_f, acc), cs[k])
        V_lo[r_idx] = acc[0]
        V_hi[r_idx] = acc[1]

    var_B1 = run_var_taylor_fast(sc_B, I9, I9, 1, pp)
    Df_abs = np.array([np.maximum(np.abs(var_B1[r_idx][1][0]), np.abs(var_B1[r_idx][1][1])) for r_idx in range(9)])
    M_inf = float(up(np.max(np.sum(Df_abs, axis=1)) * (1.0 + 1e-13)))
    hM = nextafter(h_f * M_inf, INF)
    if hM >= 0.75:
        return None
    v_rad = nextafter(hM / nextafter(1.0 - hM, NINF), INF)
    BV_lo = dn(I9 - v_rad)
    BV_hi = up(I9 + v_rad)

    var_Bp = run_var_taylor_fast(sc_B, BV_lo, BV_hi, p_var, pp)
    hp = (1.0, 1.0)
    hs = (h_f, h_f)
    for _ in range(p_var):
        hp = s_mul(hp, hs)
    for r_idx in range(9):
        rem_r = v_smul(hp, var_Bp[r_idx][p_var])
        V_lo[r_idx] = dn(V_lo[r_idx] + rem_r[0])
        V_hi[r_idx] = up(V_hi[r_idx] + rem_r[1])
    return V_lo, V_hi


# ==============================================================================
# 6. Exact 128-bit Bigint Interval Taylor Step at Center Y_hat
# ==============================================================================
def lc_taylor_center_bigint(Y_hat, h_bi, pp, order):
    _, _, _, _, _, mc, _, fa, fb, cRa, cRb, _, _, _, _ = pp
    z = (0, 0)
    u1 = [z] * (order + 1)
    u2 = [z] * (order + 1)
    w1 = [z] * order
    w2 = [z] * order
    Rx = [z] * order
    Ry = [z] * order
    Vx = [z] * order
    Vy = [z] * order
    hb = [z] * order
    ts = [z] * order

    u1[0] = (Y_hat[0], Y_hat[0])
    u2[0] = (Y_hat[1], Y_hat[1])
    w1[0] = (Y_hat[2], Y_hat[2])
    w2[0] = (Y_hat[3], Y_hat[3])
    u1[1] = w1[0]
    u2[1] = w2[0]
    Rx[0] = (Y_hat[4], Y_hat[4])
    Ry[0] = (Y_hat[5], Y_hat[5])
    Vx[0] = (Y_hat[6], Y_hat[6])
    Vy[0] = (Y_hat[7], Y_hat[7])
    hb[0] = (Y_hat[8], Y_hat[8])

    rn = [z] * order
    rx = [z] * order
    ry = [z] * order
    dax = [z] * order
    day = [z] * order
    dbx = [z] * order
    dby = [z] * order
    sa = [z] * order
    sb = [z] * order
    pa = [z] * order
    pb = [z] * order
    Fpx = [z] * order
    Fpy = [z] * order
    aRx = [z] * order
    aRy = [z] * order
    Lwx = [z] * order
    Lwy = [z] * order
    LTF1 = [z] * order
    LTF2 = [z] * order

    for k in range(order - 1):
        rn_lo = rn_hi = rx_lo = rx_hi = ry_lo = ry_hi = 0
        for j in range(k + 1):
            kj = k - j
            a1l, a1h = bi_mul(*u1[j], *u1[kj])
            a2l, a2h = bi_mul(*u2[j], *u2[kj])
            c12l, c12h = bi_mul(*u1[j], *u2[kj])
            rn_lo += a1l + a2l
            rn_hi += a1h + a2h
            rx_lo += a1l - a2h
            rx_hi += a1h - a2l
            ry_lo += c12l << 1
            ry_hi += c12h << 1
        rn[k] = (rn_lo, rn_hi)
        rx[k] = (rx_lo, rx_hi)
        ry[k] = (ry_lo, ry_hi)

        k1 = k + 1
        ts[k1] = bi_div_int(rn_lo, rn_hi, k1)

        sRxl = sRxh = sRyl = sRyh = 0
        for j in range(k + 1):
            kj = k - j
            p1l, p1h = bi_mul(*rn[j], *Vx[kj])
            p2l, p2h = bi_mul(*rn[j], *Vy[kj])
            sRxl += p1l
            sRxh += p1h
            sRyl += p2l
            sRyh += p2h
        Rx[k1] = bi_div_int(sRxl, sRxh, k1)
        Ry[k1] = bi_div_int(sRyl, sRyh, k1)

        frxl, frxh = bi_mul(*fa, *rx[k])
        fryl, fryh = bi_mul(*fa, *ry[k])
        dax[k] = (Rx[k][0] + frxl, Rx[k][1] + frxh)
        day[k] = (Ry[k][0] + fryl, Ry[k][1] + fryh)
        brxl, brxh = bi_mul(*fb, *rx[k])
        bryl, bryh = bi_mul(*fb, *ry[k])
        dbx[k] = (Rx[k][0] - brxh, Rx[k][1] - brxl)
        dby[k] = (Ry[k][0] - bryh, Ry[k][1] - bryl)

        sal = sah = sbl = sbh = 0
        for j in range(k + 1):
            kj = k - j
            p1l, p1h = bi_mul(*dax[j], *dax[kj])
            p2l, p2h = bi_mul(*day[j], *day[kj])
            sal += p1l + p2l
            sah += p1h + p2h
            q1l, q1h = bi_mul(*dbx[j], *dbx[kj])
            q2l, q2h = bi_mul(*dby[j], *dby[kj])
            sbl += q1l + q2l
            sbh += q1h + q2h
        sa[k] = (sal, sah)
        sb[k] = (sbl, sbh)

        if k == 0:
            sqal, sqah = bi_sqrt(sal, sah)
            sqbl, sqbh = bi_sqrt(sbl, sbh)
            da3l, da3h = bi_mul(sal, sah, sqal, sqah)
            db3l, db3h = bi_mul(sbl, sbh, sqbl, sqbh)
            pa[0] = bi_div(ONE, ONE, da3l, da3h)
            pb[0] = bi_div(ONE, ONE, db3l, db3h)
        else:
            bal = bah = bbl = bbh = 0
            for j in range(1, k + 1):
                f2 = -(2 * k + j)
                p1l, p1h = bi_mul(*sa[j], *pa[k - j])
                q1l, q1h = bi_mul(*sb[j], *pb[k - j])
                bal += f2 * p1h
                bah += f2 * p1l
                bbl += f2 * q1h
                bbh += f2 * q1l
            pa[k] = bi_div(bal, bah, (2 * k) * sa[0][0], (2 * k) * sa[0][1])
            pb[k] = bi_div(bbl, bbh, (2 * k) * sb[0][0], (2 * k) * sb[0][1])

        gaxl = gaxh = gayl = gayh = gbxl = gbxh = gbyl = gbyh = 0
        for j in range(k + 1):
            kj = k - j
            p1l, p1h = bi_mul(*dax[j], *pa[kj])
            p2l, p2h = bi_mul(*day[j], *pa[kj])
            gaxl += p1l
            gaxh += p1h
            gayl += p2l
            gayh += p2h
            q1l, q1h = bi_mul(*dbx[j], *pb[kj])
            q2l, q2h = bi_mul(*dby[j], *pb[kj])
            gbxl += q1l
            gbxh += q1h
            gbyl += q2l
            gbyh += q2h
        Fpx[k] = (mc * (gbxl - gaxh), mc * (gbxh - gaxl))
        Fpy[k] = (mc * (gbyl - gayh), mc * (gbyh - gayl))
        r1l, r1h = bi_mul(*cRa, gaxl, gaxh)
        r2l, r2h = bi_mul(*cRb, gbxl, gbxh)
        aRx[k] = (r1l + r2l, r1h + r2h)
        r3l, r3h = bi_mul(*cRa, gayl, gayh)
        r4l, r4h = bi_mul(*cRb, gbyl, gbyh)
        aRy[k] = (r3l + r4l, r3h + r4h)

        sVxl = sVxh = sVyl = sVyh = 0
        for j in range(k + 1):
            kj = k - j
            p1l, p1h = bi_mul(*rn[j], *aRx[kj])
            p2l, p2h = bi_mul(*rn[j], *aRy[kj])
            sVxl += p1l
            sVxh += p1h
            sVyl += p2l
            sVyh += p2h
        Vx[k1] = bi_div_int(sVxl, sVxh, k1)
        Vy[k1] = bi_div_int(sVyl, sVyh, k1)

        sLwxl = sLwxh = sLwyl = sLwyh = slt1l = slt1h = slt2l = slt2h = 0
        for j in range(k + 1):
            kj = k - j
            p1l, p1h = bi_mul(*u1[j], *w1[kj])
            p2l, p2h = bi_mul(*u2[j], *w2[kj])
            sLwxl += p1l - p2h
            sLwxh += p1h - p2l
            p3l, p3h = bi_mul(*u2[j], *w1[kj])
            p4l, p4h = bi_mul(*u1[j], *w2[kj])
            sLwyl += p3l + p4l
            sLwyh += p3h + p4h
            q1l, q1h = bi_mul(*u1[j], *Fpx[kj])
            q2l, q2h = bi_mul(*u2[j], *Fpy[kj])
            slt1l += q1l + q2l
            slt1h += q1h + q2h
            q3l, q3h = bi_mul(*u2[j], *Fpx[kj])
            q4l, q4h = bi_mul(*u1[j], *Fpy[kj])
            slt2l += q4l - q3h
            slt2h += q4h - q3l
        Lwx[k] = (sLwxl, sLwxh)
        Lwy[k] = (sLwyl, sLwyh)
        LTF1[k] = (slt1l, slt1h)
        LTF2[k] = (slt2l, slt2h)

        shbl = shbh = 0
        for j in range(k + 1):
            kj = k - j
            p1l, p1h = bi_mul(*Lwx[j], *Fpx[kj])
            p2l, p2h = bi_mul(*Lwy[j], *Fpy[kj])
            shbl += p1l + p2l
            shbh += p1h + p2h
        hb[k1] = bi_div_int(shbl << 1, shbh << 1, k1)

        su1l = su1h = su2l = su2h = 0
        for j in range(k + 1):
            kj = k - j
            p1l, p1h = bi_mul(*hb[j], *u1[kj])
            p2l, p2h = bi_mul(*rn[j], *LTF1[kj])
            su1l += p1l + p2l
            su1h += p1h + p2h
            q1l, q1h = bi_mul(*hb[j], *u2[kj])
            q2l, q2h = bi_mul(*rn[j], *LTF2[kj])
            su2l += q1l + q2l
            su2h += q1h + q2h
        w1[k1] = bi_div_int(su1l, su1h, 2 * k1)
        w2[k1] = bi_div_int(su2l, su2h, 2 * k1)
        if k + 2 < order:
            u1[k + 2] = bi_div_int(w1[k1][0], w1[k1][1], k + 2)
            u2[k + 2] = bi_div_int(w2[k1][0], w2[k1][1], k + 2)

    def horner_bi(c_list):
        al, ah = c_list[order - 1]
        for k in range(order - 2, -1, -1):
            pl, ph = bi_mul(al, ah, h_bi, h_bi)
            al = pl + c_list[k][0]
            ah = ph + c_list[k][1]
        return al, ah

    res_9 = [horner_bi(cl) for cl in (u1, u2, w1, w2, Rx, Ry, Vx, Vy, hb)]
    dt_bi = horner_bi(ts)
    return res_9, dt_bi


# ==============================================================================
# 7. Exact Rigorous Pair-Switch Map (128-bit center + float64 IV 9x9 Jacobian)
# ==============================================================================
def switch_center_bigint(Y_hat, pair_old, pair_new):
    a, b = pair_old
    c = 3 - a - b
    ma, mb, mc = MASSES[a], MASSES[b], MASSES[c]
    mab = ma + mb

    u1 = (Y_hat[0], Y_hat[0])
    u2 = (Y_hat[1], Y_hat[1])
    w1 = (Y_hat[2], Y_hat[2])
    w2 = (Y_hat[3], Y_hat[3])
    Rx = (Y_hat[4], Y_hat[4])
    Ry = (Y_hat[5], Y_hat[5])
    Vx = (Y_hat[6], Y_hat[6])
    Vy = (Y_hat[7], Y_hat[7])

    u1s = bi_sqr(*u1)
    u2s = bi_sqr(*u2)
    rn = (u1s[0] + u2s[0], u1s[1] + u2s[1])
    rx = (u1s[0] - u2s[1], u1s[1] - u2s[0])
    u12 = bi_mul(*u1, *u2)
    ry = (u12[0] << 1, u12[1] << 1)
    p1 = bi_mul(*u1, *w1)
    p2 = bi_mul(*u2, *w2)
    p3 = bi_mul(*u2, *w1)
    p4 = bi_mul(*u1, *w2)
    vrx = bi_div((p1[0] - p2[1]) << 1, (p1[1] - p2[0]) << 1, *rn)
    vry = bi_div((p3[0] + p4[0]) << 1, (p3[1] + p4[1]) << 1, *rn)

    q = [None] * 3
    v = [None] * 3
    q[c] = (bi_div_int(mab * Rx[0], mab * Rx[1], 12), bi_div_int(mab * Ry[0], mab * Ry[1], 12))
    v[c] = (bi_div_int(mab * Vx[0], mab * Vx[1], 12), bi_div_int(mab * Vy[0], mab * Vy[1], 12))
    cmqx = bi_div_int(-mc * Rx[1], -mc * Rx[0], 12)
    cmqy = bi_div_int(-mc * Ry[1], -mc * Ry[0], 12)
    cmvx = bi_div_int(-mc * Vx[1], -mc * Vx[0], 12)
    cmvy = bi_div_int(-mc * Vy[1], -mc * Vy[0], 12)
    f_brx = bi_div_int(mb * rx[0], mb * rx[1], mab)
    f_bry = bi_div_int(mb * ry[0], mb * ry[1], mab)
    f_arx = bi_div_int(ma * rx[0], ma * rx[1], mab)
    f_ary = bi_div_int(ma * ry[0], ma * ry[1], mab)
    f_bvx = bi_div_int(mb * vrx[0], mb * vrx[1], mab)
    f_bvy = bi_div_int(mb * vry[0], mb * vry[1], mab)
    f_avx = bi_div_int(ma * vrx[0], ma * vrx[1], mab)
    f_avy = bi_div_int(ma * vry[0], ma * vry[1], mab)
    q[a] = ((cmqx[0] - f_brx[1], cmqx[1] - f_brx[0]), (cmqy[0] - f_bry[1], cmqy[1] - f_bry[0]))
    q[b] = ((cmqx[0] + f_arx[0], cmqx[1] + f_arx[1]), (cmqy[0] + f_ary[0], cmqy[1] + f_ary[1]))
    v[a] = ((cmvx[0] - f_bvx[1], cmvx[1] - f_bvx[0]), (cmvy[0] - f_bvy[1], cmvy[1] - f_bvy[0]))
    v[b] = ((cmvx[0] + f_avx[0], cmvx[1] + f_avx[1]), (cmvy[0] + f_avy[0], cmvy[1] + f_avy[1]))

    an, bn = pair_new
    cn = 3 - an - bn
    man, mbn = MASSES[an], MASSES[bn]
    mabn = man + mbn
    rnx = (q[bn][0][0] - q[an][0][1], q[bn][0][1] - q[an][0][0])
    rny = (q[bn][1][0] - q[an][1][1], q[bn][1][1] - q[an][1][0])
    vrnx = (v[bn][0][0] - v[an][0][1], v[bn][0][1] - v[an][0][0])
    vrny = (v[bn][1][0] - v[an][1][1], v[bn][1][1] - v[an][1][0])
    cmnx = bi_div_int(man * q[an][0][0] + mbn * q[bn][0][0], man * q[an][0][1] + mbn * q[bn][0][1], mabn)
    cmny = bi_div_int(man * q[an][1][0] + mbn * q[bn][1][0], man * q[an][1][1] + mbn * q[bn][1][1], mabn)
    cmvnx = bi_div_int(man * v[an][0][0] + mbn * v[bn][0][0], man * v[an][0][1] + mbn * v[bn][0][1], mabn)
    cmvny = bi_div_int(man * v[an][1][0] + mbn * v[bn][1][0], man * v[an][1][1] + mbn * v[bn][1][1], mabn)
    Rnx = (q[cn][0][0] - cmnx[1], q[cn][0][1] - cmnx[0])
    Rny = (q[cn][1][0] - cmny[1], q[cn][1][1] - cmny[0])
    Vnx = (v[cn][0][0] - cmvnx[1], v[cn][0][1] - cmvnx[0])
    Vny = (v[cn][1][0] - cmvny[1], v[cn][1][1] - cmvny[0])

    r2x = bi_sqr(*rnx)
    r2y = bi_sqr(*rny)
    rn_abs = bi_sqrt(r2x[0] + r2y[0], r2x[1] + r2y[1])
    if rnx[0] + rnx[1] >= 0:
        branch = "pos_x"
        un1 = bi_sqrt((rn_abs[0] + rnx[0]) >> 1, -((-(rn_abs[1] + rnx[1])) >> 1))
        un2 = bi_div(*rny, un1[0] << 1, un1[1] << 1)
    else:
        branch = "neg_x_pos_y" if (rny[0] + rny[1] >= 0) else "neg_x_neg_y"
        u2_pos = bi_sqrt((rn_abs[0] - rnx[1]) >> 1, -((-(rn_abs[1] - rnx[0])) >> 1))
        un2 = u2_pos if branch == "neg_x_pos_y" else (-u2_pos[1], -u2_pos[0])
        un1 = bi_div(*rny, un2[0] << 1, un2[1] << 1)

    q1 = bi_mul(*un1, *vrnx)
    q2 = bi_mul(*un2, *vrny)
    q3 = bi_mul(*un2, *vrnx)
    q4 = bi_mul(*un1, *vrny)
    wn1 = ((q1[0] + q2[0]) >> 1, -((-(q1[1] + q2[1])) >> 1))
    wn2 = ((q4[0] - q3[1]) >> 1, -((-(q4[1] - q3[0])) >> 1))
    w1s = bi_sqr(*wn1)
    w2s = bi_sqr(*wn2)
    hbn = bi_div(((w1s[0] + w2s[0]) << 1) - (mabn << B), ((w1s[1] + w2s[1]) << 1) - (mabn << B), *rn_abs)
    return [un1, un2, wn1, wn2, Rnx, Rny, Vnx, Vny, hbn], branch


def switch_jacobian_fast(Y_hull_lo, Y_hull_hi, pair_old, pair_new, branch):
    class J1:
        __slots__ = ("v", "d")

        def __init__(self, v, d):
            self.v = v
            self.d = d

        def __add__(self, o):
            return J1(s_add(self.v, o.v), v_add(self.d, o.d))

        def __sub__(self, o):
            return J1(s_sub(self.v, o.v), v_sub(self.d, o.d))

        def __neg__(self):
            return J1(s_neg(self.v), (-self.d[1], -self.d[0]))

        def mul_j(self, o):
            return J1(s_mul(self.v, o.v), v_add(v_smul(self.v, o.d), v_smul(o.v, self.d)))

        def mul_s(self, s):
            return J1(s_mul(self.v, s), v_smul(s, self.d))

        def mul_c(self, c):
            return J1(s_scale(self.v, c), v_cscale(c, self.d))

        def div_j(self, o):
            q = s_div(self.v, o.v)
            return J1(q, v_sdiv(v_sub(self.d, v_smul(q, o.d)), o.v))

        def sqr(self):
            return J1(s_sqr(self.v), v_smul(s_scale(self.v, 2.0), self.d))

        def sqrt(self):
            s = s_sqrt(self.v)
            return J1(s, v_sdiv(self.d, s_scale(s, 2.0)))

    I9 = np.eye(9)
    vars9 = [J1((float(Y_hull_lo[k]), float(Y_hull_hi[k])), (I9[k], I9[k])) for k in range(9)]
    u1, u2, w1, w2, Rx, Ry, Vx, Vy, _ = vars9

    a, b = pair_old
    c = 3 - a - b
    ma, mb, mc = MASSES[a], MASSES[b], MASSES[c]
    mab = ma + mb
    rn = u1.sqr() + u2.sqr()
    rx = u1.sqr() - u2.sqr()
    ry = u1.mul_j(u2).mul_c(2.0)
    vrx = (u1.mul_j(w1) - u2.mul_j(w2)).mul_c(2.0).div_j(rn)
    vry = (u2.mul_j(w1) + u1.mul_j(w2)).mul_c(2.0).div_j(rn)

    q = [None] * 3
    v = [None] * 3
    c_mab12 = bi_to_f64_iv(*bi_rat(mab, 12))
    c_mc12 = bi_to_f64_iv(*bi_rat(-mc, 12))
    c_bm = bi_to_f64_iv(*bi_rat(mb, mab))
    c_am = bi_to_f64_iv(*bi_rat(ma, mab))
    q[c] = (Rx.mul_s(c_mab12), Ry.mul_s(c_mab12))
    v[c] = (Vx.mul_s(c_mab12), Vy.mul_s(c_mab12))
    cmqx, cmqy = Rx.mul_s(c_mc12), Ry.mul_s(c_mc12)
    cmvx, cmvy = Vx.mul_s(c_mc12), Vy.mul_s(c_mc12)
    q[a] = (cmqx - rx.mul_s(c_bm), cmqy - ry.mul_s(c_bm))
    q[b] = (cmqx + rx.mul_s(c_am), cmqy + ry.mul_s(c_am))
    v[a] = (cmvx - vrx.mul_s(c_bm), cmvy - vry.mul_s(c_bm))
    v[b] = (cmvx + vrx.mul_s(c_am), cmvy + vry.mul_s(c_am))

    an, bn = pair_new
    cn = 3 - an - bn
    man, mbn = MASSES[an], MASSES[bn]
    mabn = man + mbn
    c_man = bi_to_f64_iv(*bi_rat(man, mabn))
    c_mbn = bi_to_f64_iv(*bi_rat(mbn, mabn))
    rnx = q[bn][0] - q[an][0]
    rny = q[bn][1] - q[an][1]
    vrnx = v[bn][0] - v[an][0]
    vrny = v[bn][1] - v[an][1]
    Rnx = q[cn][0] - (q[an][0].mul_s(c_man) + q[bn][0].mul_s(c_mbn))
    Rny = q[cn][1] - (q[an][1].mul_s(c_man) + q[bn][1].mul_s(c_mbn))
    Vnx = v[cn][0] - (v[an][0].mul_s(c_man) + v[bn][0].mul_s(c_mbn))
    Vny = v[cn][1] - (v[an][1].mul_s(c_man) + v[bn][1].mul_s(c_mbn))

    rn_abs = (rnx.sqr() + rny.sqr()).sqrt()
    if branch == "pos_x":
        un1 = ((rn_abs + rnx).mul_c(0.5)).sqrt()
        un2 = rny.div_j(un1.mul_c(2.0))
    else:
        u2p = ((rn_abs - rnx).mul_c(0.5)).sqrt()
        un2 = u2p if branch == "neg_x_pos_y" else (-u2p)
        un1 = rny.div_j(un2.mul_c(2.0))

    wn1 = (un1.mul_j(vrnx) + un2.mul_j(vrny)).mul_c(0.5)
    wn2 = (un1.mul_j(vrny) - un2.mul_j(vrnx)).mul_c(0.5)
    c_mabn = J1((float(mabn), float(mabn)), (np.zeros(9), np.zeros(9)))
    hbn = ((wn1.sqr() + wn2.sqr()).mul_c(2.0) - c_mabn).div_j(rn_abs)

    outs = (un1, un2, wn1, wn2, Rnx, Rny, Vnx, Vny, hbn)
    return np.array([o.d[0] for o in outs]), np.array([o.d[1] for o in outs])


# ==============================================================================
# 8. Main Validated Integration (t = 0 -> T ~ 64) + Escape/No-Collision Proof
# ==============================================================================
def main():
    t0 = time.time()
    # Exact initial data in pair (1, 2) (m_2 = 4, m_3 = 5, m_1 = 3):
    # r = (3, 0), R = (4/3, 4), vr = (0, 0), vR = (0, 0) => u = (sqrt(3), 0), w = (0, 0), h_bin = -3
    u1_0 = bi_sqrt(3 << B, 3 << B)
    Rx_0 = bi_rat(4, 3)
    Y0_bi = [u1_0, (0, 0), (0, 0), (0, 0), Rx_0, (4 << B, 4 << B), (0, 0), (0, 0), (-3 << B, -3 << B)]
    Y_hat = [(lo + hi) >> 1 for lo, hi in Y0_bi]
    e_lo = np.array([bi_to_f64_iv(lo - mid, hi - mid)[0] for (lo, hi), mid in zip(Y0_bi, Y_hat)])
    e_hi = np.array([bi_to_f64_iv(lo - mid, hi - mid)[1] for (lo, hi), mid in zip(Y0_bi, Y_hat)])
    Q = np.eye(9)

    pair = (1, 2)
    pp = pair_params(pair)
    t_lo = 0.0
    t_hi = 0.0
    p_center = 18
    p_var = 9
    tol = 1e-22
    prev_h = 0.04
    steps = 0
    switches = 0

    while True:
        yh_lo = np.array([bi_to_f64_iv(v, v)[0] for v in Y_hat])
        yh_hi = np.array([bi_to_f64_iv(v, v)[1] for v in Y_hat])
        Qe = iv_matmul((Q, Q), (e_lo[:, None], e_hi[:, None]))
        Y_lo = dn(yh_lo + Qe[0][:, 0])
        Y_hi = up(yh_hi + Qe[1][:, 0])
        # Convex hull of Y_iv and Y_hat (guarantees [Y_hat, Y] subseteq Y_hull for Mean Value Theorem)
        Y_hull_lo = np.minimum(Y_lo, yh_lo)
        Y_hull_hi = np.maximum(Y_hi, yh_hi)

        # Pair switch check on center
        u1f, u2f = Y_hat[0] / ONE, Y_hat[1] / ONE
        Rxf, Ryf = Y_hat[4] / ONE, Y_hat[5] / ONE
        rxf = u1f * u1f - u2f * u2f
        ryf = 2.0 * u1f * u2f
        a, b = pair
        c = 3 - a - b
        ma, mb, mc = MASSES[a], MASSES[b], MASSES[c]
        mab = ma + mb
        d_cur = u1f * u1f + u2f * u2f
        d_ca = math.hypot(Rxf + (mb / mab) * rxf, Ryf + (mb / mab) * ryf)
        d_cb = math.hypot(Rxf - (ma / mab) * rxf, Ryf - (ma / mab) * ryf)
        best_p = pair
        best_d = d_cur
        if d_ca < best_d:
            best_p = tuple(sorted((a, c)))
            best_d = d_ca
        if d_cb < best_d:
            best_p = tuple(sorted((b, c)))
            best_d = d_cb
        if best_p != pair and best_d < 0.8 * d_cur:
            new_bi, branch = switch_center_bigint(Y_hat, pair, best_p)
            J_sw = switch_jacobian_fast(Y_hull_lo, Y_hull_hi, pair, best_p, branch)
            Y_hat_new = [(lo + hi) >> 1 for lo, hi in new_bi]
            z_lo = np.array([bi_to_f64_iv(lo - m, hi - m)[0] for (lo, hi), m in zip(new_bi, Y_hat_new)])
            z_hi = np.array([bi_to_f64_iv(lo - m, hi - m)[1] for (lo, hi), m in zip(new_bi, Y_hat_new)])
            JQ = iv_matmul(J_sw, (Q, Q))
            M_mid = 0.5 * (JQ[0] + JQ[1])
            sc_vec = up(0.5 * up(e_hi - e_lo)) + 1e-300
            Q_new, _ = np.linalg.qr(M_mid * sc_vec[None, :])
            Q_new_inv = iv_inv_near_orth(Q_new)
            t1 = iv_matmul(Q_new_inv, (z_lo[:, None], z_hi[:, None]))
            t2 = iv_matmul(iv_matmul(Q_new_inv, JQ), (e_lo[:, None], e_hi[:, None]))
            e_lo = dn(t1[0][:, 0] + t2[0][:, 0])
            e_hi = up(t1[1][:, 0] + t2[1][:, 0])
            Y_hat = Y_hat_new
            Q = Q_new
            pair = best_p
            pp = pair_params(pair)
            switches += 1
            prev_h = min(prev_h, 0.04)
            continue

        # Early stop once pair==(1,2) and |R| > 14.0 (after final ejection!)
        if pair == (1, 2) and math.hypot(Rxf, Ryf) > 14.2:
            break

        f_Y = lc_rhs_fast(Y_hull_lo, Y_hull_hi, pp)
        assert f_Y is not None
        fY_abs = np.maximum(np.abs(f_Y[0]), np.abs(f_Y[1]))
        f_mag = float(np.max(fY_abs))
        h_f = min(0.35, 1.25 * prev_h, 0.25 / max(f_mag, 1.0))

        ok_B = False
        for _ in range(25):
            h_f = math.ldexp(round(math.ldexp(h_f, 30)), -30)
            if h_f <= 0.0:
                h_f = math.ldexp(1.0, -30)
            rad_inf = up(2.0 * up(h_f * fY_abs) + 4.0 * up(h_f * h_f * max(f_mag, 1.0)) + 1e-7)
            B_lo = dn(Y_hull_lo - rad_inf)
            B_hi = up(Y_hull_hi + rad_inf)
            f_B = lc_rhs_fast(B_lo, B_hi, pp)
            if f_B is not None:
                step_lo = np.minimum(0.0, dn(h_f * f_B[0]))
                step_hi = np.maximum(0.0, up(h_f * f_B[1]))
                rhs_lo = dn(Y_hull_lo + step_lo)
                rhs_hi = up(Y_hull_hi + step_hi)
                no_coll = (B_lo[0] > 0.0 or B_hi[0] < 0.0 or B_lo[1] > 0.0 or B_hi[1] < 0.0)
                if np.all(rhs_lo >= B_lo) and np.all(rhs_hi <= B_hi) and no_coll:
                    B_lo, B_hi = rhs_lo, rhs_hi
                    c_rem_B, c_t_rem, sc_B = taylor_scalar_fast(B_lo, B_hi, p_center, pp)
                    hp = (1.0, 1.0)
                    hs = (h_f, h_f)
                    for _ in range(p_center):
                        hp = s_mul(hp, hs)
                    rem_c = v_smul(hp, c_rem_B)
                    cur_rem = float(np.max(np.maximum(np.abs(rem_c[0]), np.abs(rem_c[1]))))
                    if cur_rem <= tol:
                        A_var = compute_var_matrix_fast(Y_hull_lo, Y_hull_hi, sc_B, h_f, pp, p_var)
                        if A_var is not None:
                            ok_B = True
                            break
                        h_f *= 0.6
                        continue
                    else:
                        h_f *= min(0.75, (tol / cur_rem) ** (1.0 / p_center) * 0.88)
                        continue
            h_f *= 0.5
        assert ok_B, f"Failed rough enclosure at step {steps}"
        prev_h = h_f

        h_bi = int(round(h_f * ONE))
        assert h_bi / ONE == h_f
        center_bi, dt_bi = lc_taylor_center_bigint(Y_hat, h_bi, pp, p_center)

        # Rigorous collision-freedom check on B_iv: |r(s)| = u1^2 + u2^2 > 0 (and sa, sb > 0 already checked)
        rn_B = s_add(s_sqr((float(B_lo[0]), float(B_hi[0]))), s_sqr((float(B_lo[1]), float(B_hi[1]))))
        assert rn_B[0] > 0.0
        # Rigorous enclosure of physical time increment dt = dt_bi + c_t_rem * h^p_center
        dt_f = bi_to_f64_iv(*dt_bi)
        rem_t = s_mul(c_t_rem, hp)
        dt_iv = s_add(dt_f, rem_t)
        assert dt_iv[0] > 0.0
        t_lo = nextafter(t_lo + dt_iv[0], NINF)
        t_hi = nextafter(t_hi + dt_iv[1], INF)

        Y_hat_new = [(lo + hi) >> 1 for lo, hi in center_bi]
        z_lo = np.array([nextafter(bi_to_f64_iv(lo - m, hi - m)[0] + float(rem_c[0][k]), NINF)
                         for k, ((lo, hi), m) in enumerate(zip(center_bi, Y_hat_new))])
        z_hi = np.array([nextafter(bi_to_f64_iv(lo - m, hi - m)[1] + float(rem_c[1][k]), INF)
                         for k, ((lo, hi), m) in enumerate(zip(center_bi, Y_hat_new))])

        AQ = iv_matmul(A_var, (Q, Q))
        M_mid = 0.5 * (AQ[0] + AQ[1])
        sc_vec = up(0.5 * up(e_hi - e_lo)) + 1e-300
        Q_new, _ = np.linalg.qr(M_mid * sc_vec[None, :])
        Q_new_inv = iv_inv_near_orth(Q_new)
        t1 = iv_matmul(Q_new_inv, (z_lo[:, None], z_hi[:, None]))
        t2 = iv_matmul(iv_matmul(Q_new_inv, AQ), (e_lo[:, None], e_hi[:, None]))
        e_lo = dn(t1[0][:, 0] + t2[0][:, 0])
        e_hi = up(t1[1][:, 0] + t2[1][:, 0])

        Y_hat = Y_hat_new
        Q = Q_new
        steps += 1

        if steps % 1000 == 0:
            Qe_cur = iv_matmul((Q, Q), (e_lo[:, None], e_hi[:, None]))
            max_rad = float(np.max(np.maximum(np.abs(Qe_cur[0]), np.abs(Qe_cur[1]))))
            print(f"step={steps:5d} t=[{t_lo:6.2f},{t_hi:6.2f}] pair={pair} |r|~{d_cur:.4f} |R|~{math.hypot(Rxf,Ryf):6.2f} max_err={max_rad:.3e} ({time.time()-t0:.1f}s)",
                  file=sys.stderr, flush=True)
            assert max_rad < 1e-2, f"Enclosure too wide: {max_rad}"

    assert pair == (1, 2)
    yh_lo = np.array([bi_to_f64_iv(v, v)[0] for v in Y_hat])
    yh_hi = np.array([bi_to_f64_iv(v, v)[1] for v in Y_hat])
    Qe = iv_matmul((Q, Q), (e_lo[:, None], e_hi[:, None]))
    Y_lo = dn(yh_lo + Qe[0][:, 0])
    Y_hi = up(yh_hi + Qe[1][:, 0])
    max_err = float(np.max(up(0.5 * up(Y_hi - Y_lo))))
    print(f"\nReached final state in {steps} steps ({switches} switches, {time.time()-t0:.2f}s), max_err = {max_err:.3e}",
          file=sys.stderr)

    u1 = (float(Y_lo[0]), float(Y_hi[0]))
    u2 = (float(Y_lo[1]), float(Y_hi[1]))
    w1 = (float(Y_lo[2]), float(Y_hi[2]))
    w2 = (float(Y_lo[3]), float(Y_hi[3]))
    Rx = (float(Y_lo[4]), float(Y_hi[4]))
    Ry = (float(Y_lo[5]), float(Y_hi[5]))
    Vx = (float(Y_lo[6]), float(Y_hi[6]))
    Vy = (float(Y_lo[7]), float(Y_hi[7]))

    rn = s_add(s_sqr(u1), s_sqr(u2))
    rx = s_sub(s_sqr(u1), s_sqr(u2))
    ry = s_scale(s_mul(u1, u2), 2.0)
    vrx = s_div(s_scale(s_sub(s_mul(u1, w1), s_mul(u2, w2)), 2.0), rn)
    vry = s_div(s_scale(s_add(s_mul(u2, w1), s_mul(u1, w2)), 2.0), rn)

    rho = s_sqrt(s_add(s_sqr(Rx), s_sqr(Ry)))
    rdot = s_div(s_add(s_mul(Rx, Vx), s_mul(Ry, Vy)), rho)
    c20_9 = bi_to_f64_iv(*bi_rat(20, 9))
    L_bin = s_mul(c20_9, s_sub(s_mul(rx, vry), s_mul(ry, vrx)))

    c5_9 = bi_to_f64_iv(*bi_rat(5, 9))
    c4_9 = bi_to_f64_iv(*bi_rat(4, 9))
    d12 = s_sqrt(s_add(s_sqr(s_add(Rx, s_mul(c5_9, rx))), s_sqr(s_add(Ry, s_mul(c5_9, ry)))))
    d13 = s_sqrt(s_add(s_sqr(s_sub(Rx, s_mul(c4_9, rx))), s_sqr(s_sub(Ry, s_mul(c4_9, ry)))))
    E_iv = s_sub(s_sub(s_sub(
        s_add(s_mul(bi_to_f64_iv(*bi_rat(10, 9)), s_add(s_sqr(vrx), s_sqr(vry))),
              s_mul(bi_to_f64_iv(*bi_rat(9, 8)), s_add(s_sqr(Vx), s_sqr(Vy)))),
        s_div((20.0, 20.0), rn)), s_div((12.0, 12.0), d12)), s_div((15.0, 15.0), d13))
    E_exact = bi_to_f64_iv(*bi_rat(-769, 60))
    assert E_iv[0] <= E_exact[1] and E_exact[0] <= E_iv[1], f"Energy mismatch: {E_iv}"

    # Verify Escape + Bounded Binary + Global Collision-Freedom Theorem with a = 1.65
    a_iv = (1.65, 1.65)
    c_iv = s_mul(c5_9, a_iv)
    gap = s_sub(rho, c_iv)
    assert gap[0] > 0.0 and rdot[0] > 0.0
    v_inf_sq = s_sub(s_sqr(rdot), s_div((24.0, 24.0), gap))
    assert v_inf_sq[0] > 0.0
    v_inf = s_sqrt(v_inf_sq)

    # C3: |r(T)| < a AND 20 / (-E + (9/8)*v_inf^2 - 27/gap) < a
    assert rn[1] < a_iv[0]
    E_out_min = s_sub(s_mul(bi_to_f64_iv(*bi_rat(9, 8)), v_inf_sq), s_div((27.0, 27.0), gap))
    neg_E_bin_min = s_add(s_neg(E_exact), E_out_min)
    assert neg_E_bin_min[0] > 0.0
    r_max_forever = s_div((20.0, 20.0), neg_E_bin_min)
    assert r_max_forever[1] < a_iv[0]

    # C4: |L_bin(T)| > Delta_L_max = (20*a^2 / v_inf) * (1/(2*gap^2) + c/(3*gap^3))
    inv3 = bi_to_f64_iv(*bi_rat(1, 3))
    dL_max = s_mul(
        s_div(s_scale(s_sqr(a_iv), 20.0), v_inf),
        s_add(s_div((0.5, 0.5), s_sqr(gap)), s_div(s_mul(c_iv, inv3), s_mul(gap, s_sqr(gap)))),
    )
    L_abs_lo = min(abs(L_bin[0]), abs(L_bin[1])) if (L_bin[0] > 0.0 or L_bin[1] < 0.0) else 0.0
    L_forever_lo = nextafter(L_abs_lo - dL_max[1], NINF)
    assert L_forever_lo > 0.0
    # Explicit positive lower bound on |r(t)| >= 9 * L_forever_lo^2 / 800 for all t >= T!
    r_min_forever = s_div(s_scale(s_sqr((L_forever_lo, L_forever_lo)), 9.0), (800.0, 800.0))[0]
    assert r_min_forever > 0.0

    print(f"CERTIFIED PERMANENT COLLISION-FREE ESCAPE AT T in [{t_lo:.10f}, {t_hi:.10f}]:", file=sys.stderr)
    print(f"  Energy check: E in [{E_iv[0]:.10f}, {E_iv[1]:.10f}] (exact -769/60 = {-769/60:.10f})", file=sys.stderr)
    print(f"  |R(T)|        in [{rho[0]:.10f}, {rho[1]:.10f}]", file=sys.stderr)
    print(f"  d|R|/dt(T)    in [{rdot[0]:.10f}, {rdot[1]:.10f}] => v_inf >= {v_inf[0]:.8f} > 0", file=sys.stderr)
    print(f"  |r(T)|        in [{rn[0]:.10f}, {rn[1]:.10f}]", file=sys.stderr)
    print(f"  Permanent |r(t)| <= {r_max_forever[1]:.8f} < a = {a_iv[0]} for all t >= T", file=sys.stderr)
    print(f"  |L_bin(T)|    >= {L_abs_lo:.8f} > Delta_L_max <= {dL_max[1]:.8f}", file=sys.stderr)
    print(f"  Permanent |L_bin(t)| >= {L_forever_lo:.8f} > 0 => |r(t)| >= {r_min_forever:.8f} > 0 FOREVER!", file=sys.stderr)
    print(f"  Total runtime: {time.time() - t0:.2f}s", file=sys.stderr)
    print(json.dumps({"interval": ["1", "1"]}))


if __name__ == "__main__":
    main()
