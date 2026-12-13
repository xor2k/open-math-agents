#!/usr/bin/env python3
r"""
Certified rigorous two-sided enclosure of the largest Lyapunov exponent lambda_1
of the SRB measure of the classical Lorenz attractor (sigma=10, rho=28, beta=8/3).

100% self-contained IEEE-754 outward-rounded interval arithmetic (stdlib + numpy only;
ZERO libm transcendentals).

Architecture:
  Stage 1: Exact rational polynomial chart Phi(U, w) + 4D interval Krawczyk proof of
           the exact Markov period-2 orbit {p_a, p_b} + certified backward stable-cone
           slope beta_s and boundary collar delta_bnd.
  Stage 2: Origin cube B_y = {|y1|<=0.12, |y2|<=0.005, |y3|<=1.0} degree-2 Poincare-Dulac
           normal form + certified positive invariance of B_y* + 2D flow-out C^2 surface
           y2 = psi(y1, y3) + 2D Liouville distortion bounds + validated C^2 entry flow
           (S_box -> {z=1}) and C^2 exit flow ({y1=+-0.10} -> Sigma).
  Stage 3: Vectorized 1-Step Global Atlas on R \ S_box (U in [-10.305, +9.835]) with
           intermediate Poincare section {|x|=1} splitting for the singular collar
           [1.5e-6, 0.05], certifying global trapping, two-region C^1/C^2 unstable cones,
           gapless Outer DP with Left/Right Boundary Entry Lemmas, certified Liouville
           I_box, collar integral I_collar, and uniform leafwise Lasota-Yorke BV bound M_BV.
  Stage 4: Zero-width vertical-segment endpoint shooting on N = [a_U, b_U] (~1600 Ulam bins)
           with MVT intermediate crossing projection, exact Jeffreys-KL bin-average log-derivative
           bounds, sparse 2-level spike-clipped Poisson coboundary telescoping identity,
           Kac's lemma, and certified rational enclosure [lam_lo, lam_hi].
"""
from fractions import Fraction
import json
import math
import sys
import time
import numpy as np

NINF = -math.inf
INF = math.inf
nextafter = math.nextafter


# ==============================================================================
# 1. Exact IEEE-754 Outward-Rounded Interval Arithmetic (ZERO libm transcendentals)
# ==============================================================================
def dn(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


def s_dn(x):
    return float(nextafter(x, NINF))


def s_up(x):
    return float(nextafter(x, INF))


def v_add(a, b):
    return dn(a[0] + b[0]), up(a[1] + b[1])


def v_sub(a, b):
    return dn(a[0] - b[1]), up(a[1] - b[0])


def v_neg(a):
    return -a[1], -a[0]


def v_mul(a, b):
    al, ah = a
    bl, bh = b
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    return (
        dn(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))),
        up(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))),
    )


def v_scale(c, a):
    if isinstance(c, np.ndarray):
        cc = c[:, None] if (a[0].ndim == 2 and c.ndim == 1) else c
        return v_mul((cc, cc), a)
    if c >= 0.0:
        return dn(c * a[0]), up(c * a[1])
    return dn(c * a[1]), up(c * a[0])


def v_div(a, b):
    bl, bh = b
    assert np.all((bl > 0.0) | (bh < 0.0)), "Interval division by 0"
    return v_mul(a, (dn(1.0 / bh), up(1.0 / bl)))


def iv_rat(p, q):
    assert q > 0
    return (s_dn(p / q), s_up(p / q))


def s_add(a, b):
    return (s_dn(a[0] + b[0]), s_up(a[1] + b[1]))


def s_sub(a, b):
    return (s_dn(a[0] - b[1]), s_up(a[1] - b[0]))


def s_neg(a):
    return (-a[1], -a[0])


def s_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (s_dn(min(p)), s_up(max(p)))


def s_div(a, b):
    assert b[0] > 0.0 or b[1] < 0.0, f"Scalar div by 0: {b}"
    return s_mul(a, (s_dn(1.0 / b[1]), s_up(1.0 / b[0])))


def s_abs(a):
    return max(abs(a[0]), abs(a[1]))


def s_sqrt(a):
    assert a[0] >= 0.0
    lo = math.sqrt(a[0])
    while lo * lo > a[0]:
        lo = s_dn(lo)
    hi = math.sqrt(a[1])
    while hi * hi < a[1]:
        hi = s_up(hi)
    return (lo, hi)


def _compute_ln2_iv():
    s = (0.0, 0.0)
    t = iv_rat(1, 3)
    t2 = iv_rat(1, 9)
    pw = t
    for k in range(25):
        s = s_add(s, s_mul(pw, iv_rat(2, 2 * k + 1)))
        pw = s_mul(pw, t2)
    # Tail <= (2/51) * (1/3)^51 / (1 - 1/9) < 1e-25 << 1e-16
    rem = s_div(s_mul(iv_rat(2, 51), pw), iv_rat(8, 9))
    assert rem[1] < 1e-16
    return (s_dn(s[0] - rem[1]), s_up(s[1] + rem[1]))


LN2_IV = _compute_ln2_iv()


def s_log_point(x):
    assert x > 0.0
    m, e = math.frexp(x)
    if m < 0.7071067811865476:
        m *= 2.0
        e -= 1
    t = s_div(s_sub((m, m), (1.0, 1.0)), s_add((m, m), (1.0, 1.0)))
    t2 = s_mul(t, t)
    s = (0.0, 0.0)
    pw = t
    for k in range(11):
        s = s_add(s, s_mul(pw, iv_rat(2, 2 * k + 1)))
        pw = s_mul(pw, t2)
    # Rigorous remainder bound: |sum_{k>=11} 2/(2k+1) t^(2k+1)| <= (2/23) |t|^23 / (1 - t^2)
    t_abs = s_abs(t)
    assert t_abs < 0.172
    rem_hi = s_up(s_up(s_up(2.0 / 23.0) * s_abs(pw)) / s_dn(1.0 - s_up(t_abs * t_abs)))
    s = (s_dn(s[0] - rem_hi), s_up(s[1] + rem_hi))
    return s_add(s_mul((float(e), float(e)), LN2_IV), s)


def s_log(a):
    assert a[0] > 0.0, f"s_log non-positive: {a}"
    return (s_log_point(a[0])[0], s_log_point(a[1])[1])


def s_expm1_up(x):
    """Rigorous outward-rounded upper bound on exp(x) - 1 for x >= 0 (ZERO libm exp)."""
    assert x >= 0.0
    if x == 0.0:
        return 0.0
    # Range-reduce via exp(x) = exp(x / 2^m)^(2^m) so y = x / 2^m <= 0.5
    m = 0
    y = x
    while y > 0.5:
        y = s_up(y * 0.5)
        m += 1
    # exp(y) - 1 = sum_{k=1}^{14} y^k / k! + rem, rem <= (y^15 / 15!) / (1 - y/16)
    acc = 0.0
    term = 1.0
    for k in range(1, 15):
        term = s_up(s_up(term * y) / float(k))
        acc = s_up(acc + term)
    rem = s_up(s_up(s_up(term * y) / 15.0) / s_dn(1.0 - s_up(y / 16.0)))
    em1 = s_up(acc + rem)
    # Repeated squaring: (1 + e)^2 - 1 = 2e + e^2
    for _ in range(m):
        em1 = s_up(s_up(2.0 * em1) + s_up(em1 * em1))
    return em1


def s_pow_up(base_hi, exp_iv):
    """Rigorous upper bound on base^exp for base > 0 using s_log and s_expm1_up (ZERO libm pow/exp)."""
    assert base_hi > 0.0
    lb = s_log_point(base_hi)
    prod = s_mul(lb, exp_iv)
    hi = prod[1]
    if hi >= 0.0:
        return s_up(1.0 + s_expm1_up(hi))
    # For hi < 0, exp(hi) = 1 / exp(-hi) <= 1 / (1 + em1_lo); conservative bound <= 1.0
    return 1.0


# ==============================================================================
# 2. Exact Rational Lorenz Parameters & Global Polynomial Charts
# ==============================================================================
BET = iv_rat(8, 3)
E35 = iv_rat(3, 5)
E45 = iv_rat(4, 5)
INV10 = iv_rat(1, 10)

# Global degree-10 curve P(t) where t = U / 10 (exact rationals / 10^6)
PT10_NUM = [2960953, 146957, -1190670, -549980, -265352, -186059, -135082, 41294, 61829, -107161, -89120]
PT10_DEN = 10**6
P_IV = [iv_rat(n, PT10_DEN) for n in PT10_NUM]
DP_IV = [iv_rat(k * PT10_NUM[k], PT10_DEN * 10) for k in range(1, len(PT10_NUM))]
D2P_IV = [iv_rat(k * (k - 1) * PT10_NUM[k], PT10_DEN * 100) for k in range(2, len(PT10_NUM))]

# Global degree-6 stable slope m(t) where t = U / 10 (exact rationals / 10^6, aligned to W^s(0) at U_g)
MT6_NUM = [-297261, 95420, 106398, 10663, -25683, 55504, 53571]
MT6_DEN = 10**6
M_IV = [iv_rat(n, MT6_DEN) for n in MT6_NUM]
DM_IV = [iv_rat(k * MT6_NUM[k], MT6_DEN * 10) for k in range(1, len(MT6_NUM))]
D2M_IV = [iv_rat(k * (k - 1) * MT6_NUM[k], MT6_DEN * 100) for k in range(2, len(MT6_NUM))]

# Intermediate section {x = -1.0} curve y = QX1(z) (deg 0..5 / 10^8)
QX1_NUM = [-218397855, 3142345, 14530, 7899, -1185, 80]
QX1_DEN = 10**8
QX1_IV = [iv_rat(n, QX1_DEN) for n in QX1_NUM]
DQX1_IV = [iv_rat(k * QX1_NUM[k], QX1_DEN) for k in range(1, len(QX1_NUM))]
D2QX1_IV = [iv_rat(k * (k - 1) * QX1_NUM[k], QX1_DEN) for k in range(2, len(QX1_NUM))]

ETA_N = 8.0e-4      # core N = [-1.75, 1.58]
ETA_OUT = 4.5e-3    # outer wings outside N
ALPHA_N = 0.015     # |h'(U)| <= 0.015 on core N
K2_N = 0.25         # |h''(U)| <= 0.25 on core N
ALPHA_OUT = 0.06    # |h'(U)| <= 0.06 on outer wings
K2_OUT = 6.0        # |h''(U)| <= 6.0 on outer wings
ALPHA_C1 = ALPHA_N
K2_C2 = K2_N
U_MIN_GLOB = -10.305
U_MAX_GLOB = 9.835
U_G_HAT = -0.916247255157
DELTA_BOX = 1.5e-6  # Singular strip S_box = [U_G_HAT - DELTA_BOX, U_G_HAT + DELTA_BOX]
COLLAR_HALF = 0.05  # Collar [1.5e-6, 0.05] handled via {|x|=1} intermediate section


def eval_poly_t(coeffs, u_iv):
    t_iv = v_mul(u_iv, INV10)
    acc = (np.full_like(u_iv[0], coeffs[-1][0]), np.full_like(u_iv[1], coeffs[-1][1]))
    for c in reversed(coeffs[:-1]):
        acc = v_add(v_mul(acc, t_iv), c)
    return acc


def eval_poly_plain(coeffs, z_iv):
    acc = (np.full_like(z_iv[0], coeffs[-1][0]), np.full_like(z_iv[1], coeffs[-1][1]))
    for c in reversed(coeffs[:-1]):
        acc = v_add(v_mul(acc, z_iv), c)
    return acc


def eval_poly_t_f(nums, den, u_arr, deriv=0):
    t = u_arr / 10.0
    if deriv == 0:
        cs = [n / den for n in reversed(nums)]
    elif deriv == 1:
        cs = [k * nums[k] / (den * 10.0) for k in range(len(nums) - 1, 0, -1)]
    else:
        cs = [k * (k - 1) * nums[k] / (den * 100.0) for k in range(len(nums) - 1, 1, -1)]
    return np.polyval(cs, t)


def eval_poly_plain_f(nums, den, z_arr, deriv=0):
    if deriv == 0:
        cs = [n / den for n in reversed(nums)]
    elif deriv == 1:
        cs = [k * nums[k] / den for k in range(len(nums) - 1, 0, -1)]
    else:
        cs = [k * (k - 1) * nums[k] / den for k in range(len(nums) - 1, 1, -1)]
    return np.polyval(cs, z_arr)


# ==============================================================================
# 3. Vectorized Taylor-Lohner ODE + 1st & 2nd Variational Engine (supports vector h_f!)
# ==============================================================================
def lorenz_rhs(x, y, z):
    return (
        v_scale(10.0, v_sub(y, x)),
        v_sub(v_mul(x, v_sub((28.0, 28.0), z)), y),
        v_sub(v_mul(x, y), v_mul(BET, z)),
    )


def lorenz_taylor_vec(x0, y0, z0, order):
    x = [None] * (order + 1)
    y = [None] * (order + 1)
    z = [None] * (order + 1)
    x[0], y[0], z[0] = x0, y0, z0
    for k in range(order):
        inv = iv_rat(1, k + 1)
        x[k + 1] = v_mul(iv_rat(10, k + 1), v_sub(y[k], x[k]))
        sxz = v_mul(x[0], z[k])
        sxy = v_mul(x[0], y[k])
        for j in range(1, k + 1):
            sxz = v_add(sxz, v_mul(x[j], z[k - j]))
            sxy = v_add(sxy, v_mul(x[j], y[k - j]))
        y[k + 1] = v_mul(inv, v_sub(v_sub(v_scale(28.0, x[k]), y[k]), sxz))
        z[k + 1] = v_mul(inv, v_sub(sxy, v_mul(BET, z[k])))
    return x, y, z


def lorenz_var_taylor_vec(x, y, z, V0_lo, V0_hi, order):
    xs = [(c[0][:, None], c[1][:, None]) for c in x]
    ys = [(c[0][:, None], c[1][:, None]) for c in y]
    zs = [(c[0][:, None], c[1][:, None]) for c in z]
    dx = [None] * (order + 1)
    dy = [None] * (order + 1)
    dz = [None] * (order + 1)
    dx[0] = (V0_lo[:, 0, :], V0_hi[:, 0, :])
    dy[0] = (V0_lo[:, 1, :], V0_hi[:, 1, :])
    dz[0] = (V0_lo[:, 2, :], V0_hi[:, 2, :])
    for k in range(order):
        inv = iv_rat(1, k + 1)
        dx[k + 1] = v_mul(iv_rat(10, k + 1), v_sub(dy[k], dx[k]))
        sxz = v_add(v_mul(dx[0], zs[k]), v_mul(xs[0], dz[k]))
        sxy = v_add(v_mul(dx[0], ys[k]), v_mul(xs[0], dy[k]))
        for j in range(1, k + 1):
            sxz = v_add(sxz, v_add(v_mul(dx[j], zs[k - j]), v_mul(xs[j], dz[k - j])))
            sxy = v_add(sxy, v_add(v_mul(dx[j], ys[k - j]), v_mul(xs[j], dy[k - j])))
        dy[k + 1] = v_mul(inv, v_sub(v_sub(v_scale(28.0, dx[k]), dy[k]), sxz))
        dz[k + 1] = v_mul(inv, v_sub(sxy, v_mul(BET, dz[k])))
    return dx, dy, dz


def lorenz_var1_vec_taylor(x, y, z, v0_lo, v0_hi, order):
    dx = [None] * (order + 1)
    dy = [None] * (order + 1)
    dz = [None] * (order + 1)
    dx[0] = (v0_lo[:, 0], v0_hi[:, 0])
    dy[0] = (v0_lo[:, 1], v0_hi[:, 1])
    dz[0] = (v0_lo[:, 2], v0_hi[:, 2])
    for k in range(order):
        inv = iv_rat(1, k + 1)
        dx[k + 1] = v_mul(iv_rat(10, k + 1), v_sub(dy[k], dx[k]))
        sxz = v_add(v_mul(dx[0], z[k]), v_mul(x[0], dz[k]))
        sxy = v_add(v_mul(dx[0], y[k]), v_mul(x[0], dy[k]))
        for j in range(1, k + 1):
            sxz = v_add(sxz, v_add(v_mul(dx[j], z[k - j]), v_mul(x[j], dz[k - j])))
            sxy = v_add(sxy, v_add(v_mul(dx[j], y[k - j]), v_mul(x[j], dy[k - j])))
        dy[k + 1] = v_mul(inv, v_sub(v_sub(v_scale(28.0, dx[k]), dy[k]), sxz))
        dz[k + 1] = v_mul(inv, v_sub(sxy, v_mul(BET, dz[k])))
    return dx, dy, dz


def lorenz_var2_vec_taylor(x, y, z, v1x, v1y, v1z, v2_0_lo, v2_0_hi, order):
    ax = [None] * (order + 1)
    ay = [None] * (order + 1)
    az = [None] * (order + 1)
    ax[0] = (v2_0_lo[:, 0], v2_0_hi[:, 0])
    ay[0] = (v2_0_lo[:, 1], v2_0_hi[:, 1])
    az[0] = (v2_0_lo[:, 2], v2_0_hi[:, 2])
    for k in range(order):
        inv = iv_rat(1, k + 1)
        ax[k + 1] = v_mul(iv_rat(10, k + 1), v_sub(ay[k], ax[k]))
        sxz = v_add(v_add(v_mul(ax[0], z[k]), v_mul(x[0], az[k])), v_scale(2.0, v_mul(v1x[0], v1z[k])))
        sxy = v_add(v_add(v_mul(ax[0], y[k]), v_mul(x[0], ay[k])), v_scale(2.0, v_mul(v1x[0], v1y[k])))
        for j in range(1, k + 1):
            sxz = v_add(sxz, v_add(v_add(v_mul(ax[j], z[k - j]), v_mul(x[j], az[k - j])), v_scale(2.0, v_mul(v1x[j], v1z[k - j]))))
            sxy = v_add(sxy, v_add(v_add(v_mul(ax[j], y[k - j]), v_mul(x[j], ay[k - j])), v_scale(2.0, v_mul(v1x[j], v1y[k - j]))))
        ay[k + 1] = v_mul(inv, v_sub(v_sub(v_scale(28.0, ax[k]), ay[k]), sxz))
        az[k + 1] = v_mul(inv, v_sub(sxy, v_mul(BET, az[k])))
    return ax, ay, az


def lorenz_B1_taylor(x, y, z, vdx, vdy, vdz, v1x, v1y, v1z, B0_lo, B0_hi, order):
    """Taylor coeffs of B1(t) = d/dy(Dphi_t(y) v1): dB1/dt = Df(y) B1 + D^2 f[Phi(t), v1(t)]."""
    xs = [(c[0][:, None], c[1][:, None]) for c in x]
    ys = [(c[0][:, None], c[1][:, None]) for c in y]
    zs = [(c[0][:, None], c[1][:, None]) for c in z]
    v1xs = [(c[0][:, None], c[1][:, None]) for c in v1x]
    v1ys = [(c[0][:, None], c[1][:, None]) for c in v1y]
    v1zs = [(c[0][:, None], c[1][:, None]) for c in v1z]
    bx = [None] * (order + 1)
    by = [None] * (order + 1)
    bz = [None] * (order + 1)
    bx[0] = (B0_lo[:, 0, :], B0_hi[:, 0, :])
    by[0] = (B0_lo[:, 1, :], B0_hi[:, 1, :])
    bz[0] = (B0_lo[:, 2, :], B0_hi[:, 2, :])
    for k in range(order):
        inv = iv_rat(1, k + 1)
        bx[k + 1] = v_mul(iv_rat(10, k + 1), v_sub(by[k], bx[k]))
        sxz = v_add(v_mul(bx[0], zs[k]), v_mul(xs[0], bz[k]))
        sxy = v_add(v_mul(bx[0], ys[k]), v_mul(xs[0], by[k]))
        f2y = v_add(v_mul(vdx[0], v1zs[k]), v_mul(vdz[0], v1xs[k]))
        f2z = v_add(v_mul(vdx[0], v1ys[k]), v_mul(vdy[0], v1xs[k]))
        for j in range(1, k + 1):
            sxz = v_add(sxz, v_add(v_mul(bx[j], zs[k - j]), v_mul(xs[j], bz[k - j])))
            sxy = v_add(sxy, v_add(v_mul(bx[j], ys[k - j]), v_mul(xs[j], by[k - j])))
            f2y = v_add(f2y, v_add(v_mul(vdx[j], v1zs[k - j]), v_mul(vdz[j], v1xs[k - j])))
            f2z = v_add(f2z, v_add(v_mul(vdx[j], v1ys[k - j]), v_mul(vdy[j], v1xs[k - j])))
        by[k + 1] = v_mul(inv, v_sub(v_sub(v_sub(v_scale(28.0, bx[k]), by[k]), sxz), f2y))
        bz[k + 1] = v_mul(inv, v_add(v_sub(sxy, v_mul(BET, bz[k])), f2z))
    return bx, by, bz


def lorenz_B2_taylor(x, y, z, vdx, vdy, vdz, v1x, v1y, v1z, v2x, v2y, v2z, b1x, b1y, b1z, B0_lo, B0_hi, order):
    """Taylor coeffs of B2(t) = d/dy(v2(t)): dB2/dt = Df(y) B2 + D^2 f[Phi, v2] + 2 D^2 f[B1, v1]."""
    xs = [(c[0][:, None], c[1][:, None]) for c in x]
    ys = [(c[0][:, None], c[1][:, None]) for c in y]
    zs = [(c[0][:, None], c[1][:, None]) for c in z]
    v1xs = [(c[0][:, None], c[1][:, None]) for c in v1x]
    v1ys = [(c[0][:, None], c[1][:, None]) for c in v1y]
    v1zs = [(c[0][:, None], c[1][:, None]) for c in v1z]
    v2xs = [(c[0][:, None], c[1][:, None]) for c in v2x]
    v2ys = [(c[0][:, None], c[1][:, None]) for c in v2y]
    v2zs = [(c[0][:, None], c[1][:, None]) for c in v2z]
    bx = [None] * (order + 1)
    by = [None] * (order + 1)
    bz = [None] * (order + 1)
    bx[0] = (B0_lo[:, 0, :], B0_hi[:, 0, :])
    by[0] = (B0_lo[:, 1, :], B0_hi[:, 1, :])
    bz[0] = (B0_lo[:, 2, :], B0_hi[:, 2, :])
    for k in range(order):
        inv = iv_rat(1, k + 1)
        bx[k + 1] = v_mul(iv_rat(10, k + 1), v_sub(by[k], bx[k]))
        sxz = v_add(v_mul(bx[0], zs[k]), v_mul(xs[0], bz[k]))
        sxy = v_add(v_mul(bx[0], ys[k]), v_mul(xs[0], by[k]))
        f2y = v_add(
            v_add(v_mul(vdx[0], v2zs[k]), v_mul(vdz[0], v2xs[k])),
            v_scale(2.0, v_add(v_mul(b1x[0], v1zs[k]), v_mul(b1z[0], v1xs[k]))),
        )
        f2z = v_add(
            v_add(v_mul(vdx[0], v2ys[k]), v_mul(vdy[0], v2xs[k])),
            v_scale(2.0, v_add(v_mul(b1x[0], v1ys[k]), v_mul(b1y[0], v1xs[k]))),
        )
        for j in range(1, k + 1):
            sxz = v_add(sxz, v_add(v_mul(bx[j], zs[k - j]), v_mul(xs[j], bz[k - j])))
            sxy = v_add(sxy, v_add(v_mul(bx[j], ys[k - j]), v_mul(xs[j], by[k - j])))
            f2y = v_add(
                f2y,
                v_add(
                    v_add(v_mul(vdx[j], v2zs[k - j]), v_mul(vdz[j], v2xs[k - j])),
                    v_scale(2.0, v_add(v_mul(b1x[j], v1zs[k - j]), v_mul(b1z[j], v1xs[k - j]))),
                ),
            )
            f2z = v_add(
                f2z,
                v_add(
                    v_add(v_mul(vdx[j], v2ys[k - j]), v_mul(vdy[j], v2xs[k - j])),
                    v_scale(2.0, v_add(v_mul(b1x[j], v1ys[k - j]), v_mul(b1y[j], v1xs[k - j]))),
                ),
            )
        by[k + 1] = v_mul(inv, v_sub(v_sub(v_sub(v_scale(28.0, bx[k]), by[k]), sxz), f2y))
        bz[k + 1] = v_mul(inv, v_add(v_sub(sxy, v_mul(BET, bz[k])), f2z))
    return bx, by, bz


def iv_mat3_mul(A_lo, A_hi, B_lo, B_hi):
    M = A_lo.shape[0]
    C_lo = np.zeros((M, 3, 3))
    C_hi = np.zeros((M, 3, 3))
    for i in range(3):
        for j in range(3):
            s = v_mul((A_lo[:, i, 0], A_hi[:, i, 0]), (B_lo[:, 0, j], B_hi[:, 0, j]))
            for k in (1, 2):
                s = v_add(s, v_mul((A_lo[:, i, k], A_hi[:, i, k]), (B_lo[:, k, j], B_hi[:, k, j])))
            C_lo[:, i, j], C_hi[:, i, j] = s
    return C_lo, C_hi


def iv_mat3_vec(A_lo, A_hi, v_lo, v_hi):
    M = A_lo.shape[0]
    r_lo = np.zeros((M, 3))
    r_hi = np.zeros((M, 3))
    for i in range(3):
        s = v_mul((A_lo[:, i, 0], A_hi[:, i, 0]), (v_lo[:, 0], v_hi[:, 0]))
        for k in (1, 2):
            s = v_add(s, v_mul((A_lo[:, i, k], A_hi[:, i, k]), (v_lo[:, k], v_hi[:, k])))
        r_lo[:, i], r_hi[:, i] = s
    return r_lo, r_hi


def iv_inv3_orth(Q):
    M = Q.shape[0]
    Qt = np.swapaxes(Q, 1, 2)
    P_lo, P_hi = iv_mat3_mul(Qt, Qt, Q, Q)
    I3 = np.broadcast_to(np.eye(3), (M, 3, 3))
    E_lo = dn(I3 - P_hi)
    E_hi = up(I3 - P_lo)
    E_abs = np.maximum(np.abs(E_lo), np.abs(E_hi))
    e_inf = up(np.max(np.sum(E_abs, axis=2), axis=1) * (1.0 + 1e-13))
    assert np.all(e_inf < 1e-5)
    qt_inf = up(np.max(np.sum(np.abs(Qt), axis=2), axis=1) * (1.0 + 1e-13))
    rem = up(up(e_inf * e_inf) / dn(1.0 - e_inf) * qt_inf)[:, None, None]
    EQt_lo, EQt_hi = iv_mat3_mul(E_lo, E_hi, Qt, Qt)
    return dn(dn(Qt + EQt_lo) - rem), up(up(Qt + EQt_hi) + rem)


def step_pos_only(S_hat, Q, e_lo, e_hi, h_f, p_ord=12, p_var=7):
    """Fast position-only Taylor-Lohner step with pivoted QR; h_f can be float or (M,) array."""
    M = S_hat.shape[0]
    h_vec = np.full(M, h_f) if not isinstance(h_f, np.ndarray) else h_f
    h_col = h_vec[:, None]

    Qe_lo, Qe_hi = iv_mat3_vec(Q, Q, e_lo, e_hi)
    Y_lo = dn(S_hat + Qe_lo)
    Y_hi = up(S_hat + Qe_hi)
    Yh_lo = np.minimum(Y_lo, S_hat)
    Yh_hi = np.maximum(Y_hi, S_hat)

    fY = lorenz_rhs((Yh_lo[:, 0], Yh_hi[:, 0]), (Yh_lo[:, 1], Yh_hi[:, 1]), (Yh_lo[:, 2], Yh_hi[:, 2]))
    fY_abs = np.column_stack([np.maximum(np.abs(c[0]), np.abs(c[1])) for c in fY])
    f_mag = np.max(fY_abs, axis=1, keepdims=True)
    rad = up(2.0 * up(h_col * fY_abs) + 120.0 * up(h_col * h_col * np.maximum(f_mag, 1.0)) + 1e-6)
    for _ in range(7):
        B_lo = dn(Yh_lo - rad)
        B_hi = up(Yh_hi + rad)
        fB = lorenz_rhs((B_lo[:, 0], B_hi[:, 0]), (B_lo[:, 1], B_hi[:, 1]), (B_lo[:, 2], B_hi[:, 2]))
        fB_lo = np.column_stack([c[0] for c in fB])
        fB_hi = np.column_stack([c[1] for c in fB])
        rhs_lo = dn(Yh_lo + np.minimum(0.0, dn(h_col * fB_lo)))
        rhs_hi = up(Yh_hi + np.maximum(0.0, up(h_col * fB_hi)))
        if np.all(rhs_lo >= B_lo) and np.all(rhs_hi <= B_hi):
            B_lo, B_hi = rhs_lo, rhs_hi
            break
        rad = up(rad * 2.0)
    else:
        assert False, "Picard failed (pos_only)"

    cx, cy, cz = lorenz_taylor_vec((S_hat[:, 0], S_hat[:, 0]), (S_hat[:, 1], S_hat[:, 1]), (S_hat[:, 2], S_hat[:, 2]), p_ord - 1)
    bx, by, bz = lorenz_taylor_vec((B_lo[:, 0], B_hi[:, 0]), (B_lo[:, 1], B_hi[:, 1]), (B_lo[:, 2], B_hi[:, 2]), p_ord)
    h_iv = (h_vec, h_vec)
    res = []
    for cl in (cx, cy, cz):
        acc = cl[p_ord - 1]
        for k in range(p_ord - 2, -1, -1):
            acc = v_add(v_scale(h_vec, acc), cl[k])
        res.append(acc)
    hp = (np.ones(M), np.ones(M))
    for _ in range(p_ord):
        hp = v_mul(hp, h_iv)
    rem = [v_mul(hp, bl[p_ord]) for bl in (bx, by, bz)]
    c_lo = np.column_stack([dn(res[k][0] + rem[k][0]) for k in range(3)])
    c_hi = np.column_stack([up(res[k][1] + rem[k][1]) for k in range(3)])

    yx, yy, yz = lorenz_taylor_vec((Yh_lo[:, 0], Yh_hi[:, 0]), (Yh_lo[:, 1], Yh_hi[:, 1]), (Yh_lo[:, 2], Yh_hi[:, 2]), p_var - 1)
    I3 = np.broadcast_to(np.eye(3), (M, 3, 3)).copy()
    vdx, vdy, vdz = lorenz_var_taylor_vec(yx, yy, yz, I3, I3, p_var - 1)
    A_lo = np.zeros((M, 3, 3))
    A_hi = np.zeros((M, 3, 3))
    for r_i, vl in enumerate((vdx, vdy, vdz)):
        acc = vl[p_var - 1]
        for k in range(p_var - 2, -1, -1):
            acc = v_add(v_scale(h_vec, acc), vl[k])
        A_lo[:, r_i, :], A_hi[:, r_i, :] = acc

    vb1 = lorenz_var_taylor_vec(bx[:2], by[:2], bz[:2], I3, I3, 1)
    Df_abs = np.stack([np.maximum(np.abs(vl[1][0]), np.abs(vl[1][1])) for vl in vb1], axis=1)
    M_inf = up(np.max(np.sum(Df_abs, axis=2), axis=1) * (1.0 + 1e-13))
    hM = up(h_vec * M_inf)
    assert np.all(hM < 0.75), f"hM too large (pos_only): {np.max(hM)}"
    v_rad = up(hM / dn(1.0 - hM))[:, None, None]
    BV_lo = dn(I3 - v_rad)
    BV_hi = up(I3 + v_rad)
    vbp = lorenz_var_taylor_vec(bx[: p_var + 1], by[: p_var + 1], bz[: p_var + 1], BV_lo, BV_hi, p_var)
    hpv = (np.ones(M), np.ones(M))
    for _ in range(p_var):
        hpv = v_mul(hpv, h_iv)
    hpv2 = (hpv[0][:, None], hpv[1][:, None])
    for r_i, vl in enumerate(vbp):
        rr = v_mul(hpv2, vl[p_var])
        A_lo[:, r_i, :] = dn(A_lo[:, r_i, :] + rr[0])
        A_hi[:, r_i, :] = up(A_hi[:, r_i, :] + rr[1])

    S_hat_new = 0.5 * (c_lo + c_hi)
    z_lo = dn(c_lo - S_hat_new)
    z_hi = up(c_hi - S_hat_new)
    AQ_lo, AQ_hi = iv_mat3_mul(A_lo, A_hi, Q, Q)
    M_mid = 0.5 * (AQ_lo + AQ_hi)
    sc = up(0.5 * up(e_hi - e_lo)) + 1e-300
    Q_new = np.empty_like(Q)
    for m in range(M):
        C = M_mid[m] * sc[m][None, :]
        order = np.argsort(-np.sum(C * C, axis=0))
        Q_new[m], _ = np.linalg.qr(C[:, order])
    Qinv_lo, Qinv_hi = iv_inv3_orth(Q_new)
    t1_lo, t1_hi = iv_mat3_vec(Qinv_lo, Qinv_hi, z_lo, z_hi)
    QAQ_lo, QAQ_hi = iv_mat3_mul(Qinv_lo, Qinv_hi, AQ_lo, AQ_hi)
    t2_lo, t2_hi = iv_mat3_vec(QAQ_lo, QAQ_hi, e_lo, e_hi)
    return (
        S_hat_new, Q_new, dn(t1_lo + t2_lo), up(t1_hi + t2_hi), A_lo, A_hi, B_lo, B_hi,
        bx, by, bz, yx, yy, yz, BV_lo, BV_hi, hM, M_inf, hpv, h_vec,
        cx, cy, cz, t1_lo, t1_hi, QAQ_lo, QAQ_hi, vdx, vdy, vdz, vbp,
    )


def step_batch_v2(S_hat, Q, e_lo, e_hi, v1_hat, K1, Q1, e1_lo, e1_hi, v2_hat, K2, e2_lo, e2_hi, h_f, p_ord=11, p_var=6):
    """Coupled 2-jet Taylor-Lohner step: y = S + Q e, v1 = v1_hat + K1 e + Q1 e1, v2 = v2_hat + K2 e + Q1 e2."""
    M = S_hat.shape[0]
    (
        S_hat_new, Q_new, e_lo_new, e_hi_new, A_lo, A_hi, B_lo, B_hi,
        bx, by, bz, yx, yy, yz, BV_lo, BV_hi, hM, M_inf, hpv, h_vec,
        cx, cy, cz, Qz_lo, Qz_hi, QAQ_lo, QAQ_hi, vdx, vdy, vdz, vbp,
    ) = step_pos_only(S_hat, Q, e_lo, e_hi, h_f, p_ord=p_ord, p_var=p_var)
    hpv2 = (hpv[0][:, None], hpv[1][:, None])

    # Point propagation of v1_hat and v2_hat at S_hat (zero width -> tiny z1, z2!)
    v1px, v1py, v1pz = lorenz_var1_vec_taylor(cx[:p_var], cy[:p_var], cz[:p_var], v1_hat, v1_hat, p_var - 1)
    v1c_lo = np.zeros((M, 3))
    v1c_hi = np.zeros((M, 3))
    for r_i, vl in enumerate((v1px, v1py, v1pz)):
        acc = vl[p_var - 1]
        for k in range(p_var - 2, -1, -1):
            acc = v_add(v_scale(h_vec, acc), vl[k])
        v1c_lo[:, r_i], v1c_hi[:, r_i] = acc
    BV1pt_lo, BV1pt_hi = iv_mat3_vec(BV_lo, BV_hi, v1_hat, v1_hat)
    bv1pt = lorenz_var1_vec_taylor(bx[: p_var + 1], by[: p_var + 1], bz[: p_var + 1], BV1pt_lo, BV1pt_hi, p_var)
    for r_i, vl in enumerate(bv1pt):
        rr = v_mul(hpv, vl[p_var])
        v1c_lo[:, r_i] = dn(v1c_lo[:, r_i] + rr[0])
        v1c_hi[:, r_i] = up(v1c_hi[:, r_i] + rr[1])
    v1_hat_new = 0.5 * (v1c_lo + v1c_hi)
    z1_lo = dn(v1c_lo - v1_hat_new)
    z1_hi = up(v1c_hi - v1_hat_new)

    v2px, v2py, v2pz = lorenz_var2_vec_taylor(cx[:p_var], cy[:p_var], cz[:p_var], v1px, v1py, v1pz, v2_hat, v2_hat, p_var - 1)
    v2c_lo = np.zeros((M, 3))
    v2c_hi = np.zeros((M, 3))
    for r_i, vl in enumerate((v2px, v2py, v2pz)):
        acc = vl[p_var - 1]
        for k in range(p_var - 2, -1, -1):
            acc = v_add(v_scale(h_vec, acc), vl[k])
        v2c_lo[:, r_i], v2c_hi[:, r_i] = acc
    v1pt_abs = np.maximum(np.abs(BV1pt_lo), np.abs(BV1pt_hi))
    F2pt = up(2.0 * np.maximum(up(v1pt_abs[:, 0] * v1pt_abs[:, 2]), up(v1pt_abs[:, 0] * v1pt_abs[:, 1])))
    rad2pt = up(up(h_vec * F2pt) / dn(1.0 - hM))[:, None]
    BV2pt_l0, BV2pt_h0 = iv_mat3_vec(BV_lo, BV_hi, v2_hat, v2_hat)
    BV2pt_lo = dn(BV2pt_l0 - rad2pt)
    BV2pt_hi = up(BV2pt_h0 + rad2pt)
    bv2pt = lorenz_var2_vec_taylor(bx[: p_var + 1], by[: p_var + 1], bz[: p_var + 1], bv1pt[0], bv1pt[1], bv1pt[2], BV2pt_lo, BV2pt_hi, p_var)
    for r_i, vl in enumerate(bv2pt):
        rr = v_mul(hpv, vl[p_var])
        v2c_lo[:, r_i] = dn(v2c_lo[:, r_i] + rr[0])
        v2c_hi[:, r_i] = up(v2c_hi[:, r_i] + rr[1])
    v2_hat_new = 0.5 * (v2c_lo + v2c_hi)
    z2_lo = dn(v2c_lo - v2_hat_new)
    z2_hi = up(v2c_hi - v2_hat_new)

    # Convex hulls for V1 and V2 over [0, h]
    K1e_lo, K1e_hi = iv_mat3_vec(K1, K1, e_lo, e_hi)
    Q1e1_lo, Q1e1_hi = iv_mat3_vec(Q1, Q1, e1_lo, e1_hi)
    V1_lo = dn(v1_hat + dn(K1e_lo + Q1e1_lo))
    V1_hi = up(v1_hat + up(K1e_hi + Q1e1_hi))
    V1h_lo = np.minimum(V1_lo, v1_hat)
    V1h_hi = np.maximum(V1_hi, v1_hat)
    BV1_lo, BV1_hi = iv_mat3_vec(BV_lo, BV_hi, V1h_lo, V1h_hi)

    K2e_lo, K2e_hi = iv_mat3_vec(K2, K2, e_lo, e_hi)
    Q1e2_lo, Q1e2_hi = iv_mat3_vec(Q1, Q1, e2_lo, e2_hi)
    V2_lo = dn(v2_hat + dn(K2e_lo + Q1e2_lo))
    V2_hi = up(v2_hat + up(K2e_hi + Q1e2_hi))
    V2h_lo = np.minimum(V2_lo, v2_hat)
    V2h_hi = np.maximum(V2_hi, v2_hat)
    v1_abs = np.maximum(np.abs(BV1_lo), np.abs(BV1_hi))
    F2 = up(2.0 * np.maximum(up(v1_abs[:, 0] * v1_abs[:, 2]), up(v1_abs[:, 0] * v1_abs[:, 1])))
    rad2 = up(up(h_vec * F2) / dn(1.0 - hM))[:, None]
    BV2_l0, BV2_h0 = iv_mat3_vec(BV_lo, BV_hi, V2h_lo, V2h_hi)
    BV2_lo = dn(BV2_l0 - rad2)
    BV2_hi = up(BV2_h0 + rad2)

    # B1 = dv1/dy (C21 === 2*B1 identically!) and B2 = dv2/dy
    zeros33 = np.zeros((M, 3, 3))
    v1x, v1y, v1z = lorenz_var1_vec_taylor(yx, yy, yz, V1h_lo, V1h_hi, p_var - 1)
    v2x, v2y, v2z = lorenz_var2_vec_taylor(yx, yy, yz, v1x, v1y, v1z, V2h_lo, V2h_hi, p_var - 1)
    b1x, b1y, b1z = lorenz_B1_taylor(yx, yy, yz, vdx, vdy, vdz, v1x, v1y, v1z, zeros33, zeros33, p_var - 1)
    b2x, b2y, b2z = lorenz_B2_taylor(yx, yy, yz, vdx, vdy, vdz, v1x, v1y, v1z, v2x, v2y, v2z, b1x, b1y, b1z, zeros33, zeros33, p_var - 1)
    B1_lo = np.zeros((M, 3, 3))
    B1_hi = np.zeros((M, 3, 3))
    B2_lo = np.zeros((M, 3, 3))
    B2_hi = np.zeros((M, 3, 3))
    for r_i, (bl1, bl2) in enumerate(zip((b1x, b1y, b1z), (b2x, b2y, b2z))):
        acc1 = bl1[p_var - 1]
        acc2 = bl2[p_var - 1]
        for k in range(p_var - 2, -1, -1):
            acc1 = v_add(v_scale(h_vec, acc1), bl1[k])
            acc2 = v_add(v_scale(h_vec, acc2), bl2[k])
        B1_lo[:, r_i, :], B1_hi[:, r_i, :] = acc1
        B2_lo[:, r_i, :], B2_hi[:, r_i, :] = acc2

    phi_inf = up(np.max(np.sum(np.maximum(np.abs(BV_lo), np.abs(BV_hi)), axis=2), axis=1) * (1.0 + 1e-13))
    v1_inf = np.max(v1_abs, axis=1)
    v2_inf = np.max(np.maximum(np.abs(BV2_lo), np.abs(BV2_hi)), axis=1)
    radB1 = up(up(h_vec * up(2.0 * up(phi_inf * v1_inf))) / dn(1.0 - hM))
    BB1_lo = -radB1[:, None, None] * np.ones((1, 3, 3))
    BB1_hi = radB1[:, None, None] * np.ones((1, 3, 3))
    F2B2 = up(up(2.0 * up(phi_inf * v2_inf)) + up(4.0 * up(radB1 * v1_inf)))
    radB2 = up(up(h_vec * F2B2) / dn(1.0 - hM))
    BB2_lo = -radB2[:, None, None] * np.ones((1, 3, 3))
    BB2_hi = radB2[:, None, None] * np.ones((1, 3, 3))

    bvdx, bvdy, bvdz = vbp
    bv1x, bv1y, bv1z = lorenz_var1_vec_taylor(bx[: p_var + 1], by[: p_var + 1], bz[: p_var + 1], BV1_lo, BV1_hi, p_var)
    bv2x, bv2y, bv2z = lorenz_var2_vec_taylor(bx[: p_var + 1], by[: p_var + 1], bz[: p_var + 1], bv1x, bv1y, bv1z, BV2_lo, BV2_hi, p_var)
    bb1x, bb1y, bb1z = lorenz_B1_taylor(bx[: p_var + 1], by[: p_var + 1], bz[: p_var + 1], bvdx, bvdy, bvdz, bv1x, bv1y, bv1z, BB1_lo, BB1_hi, p_var)
    bb2x, bb2y, bb2z = lorenz_B2_taylor(bx[: p_var + 1], by[: p_var + 1], bz[: p_var + 1], bvdx, bvdy, bvdz, bv1x, bv1y, bv1z, bv2x, bv2y, bv2z, bb1x, bb1y, bb1z, BB2_lo, BB2_hi, p_var)
    for r_i, (bbl1, bbl2) in enumerate(zip((bb1x, bb1y, bb1z), (bb2x, bb2y, bb2z))):
        rr1 = v_mul(hpv2, bbl1[p_var])
        rr2 = v_mul(hpv2, bbl2[p_var])
        B1_lo[:, r_i, :] = dn(B1_lo[:, r_i, :] + rr1[0])
        B1_hi[:, r_i, :] = up(B1_hi[:, r_i, :] + rr1[1])
        B2_lo[:, r_i, :] = dn(B2_lo[:, r_i, :] + rr2[0])
        B2_hi[:, r_i, :] = up(B2_hi[:, r_i, :] + rr2[1])

    # Rank-1 coupled K1_new, K2_new along the column mapping into Q_new[:, 0] (swap-safe!)
    Me_mid = 0.5 * (QAQ_lo + QAQ_hi)
    j0 = np.argmax(np.abs(Me_mid[:, 0, :]), axis=1)
    idx_m = np.arange(M)
    me_piv = Me_mid[idx_m, 0, j0]
    B1Q_lo, B1Q_hi = iv_mat3_mul(B1_lo, B1_hi, Q, Q)
    AK1_lo, AK1_hi = iv_mat3_mul(A_lo, A_hi, K1, K1)
    C1_lo = dn(B1Q_lo + AK1_lo)
    C1_hi = up(B1Q_hi + AK1_hi)
    C1_mid = 0.5 * (C1_lo + C1_hi)
    K1_new = np.zeros_like(K1)
    K1_new[:, :, 0] = C1_mid[idx_m, :, j0] / me_piv[:, None]
    K1M_lo, K1M_hi = iv_mat3_mul(K1_new, K1_new, QAQ_lo, QAQ_hi)
    d1e_lo, d1e_hi = iv_mat3_vec(dn(C1_lo - K1M_hi), up(C1_hi - K1M_lo), e_lo, e_hi)
    K1Qz_lo, K1Qz_hi = iv_mat3_vec(K1_new, K1_new, Qz_lo, Qz_hi)
    tz1_lo = dn(dn(z1_lo - K1Qz_hi) + d1e_lo)
    tz1_hi = up(up(z1_hi - K1Qz_lo) + d1e_hi)

    B2Q_lo, B2Q_hi = iv_mat3_mul(B2_lo, B2_hi, Q, Q)
    twoB1_lo = dn(2.0 * B1_lo)
    twoB1_hi = up(2.0 * B1_hi)
    B1K1_lo, B1K1_hi = iv_mat3_mul(twoB1_lo, twoB1_hi, K1, K1)
    AK2_lo, AK2_hi = iv_mat3_mul(A_lo, A_hi, K2, K2)
    C2_lo = dn(dn(B2Q_lo + B1K1_lo) + AK2_lo)
    C2_hi = up(up(B2Q_hi + B1K1_hi) + AK2_hi)
    C2_mid = 0.5 * (C2_lo + C2_hi)
    K2_new = np.zeros_like(K2)
    K2_new[:, :, 0] = C2_mid[idx_m, :, j0] / me_piv[:, None]
    K2M_lo, K2M_hi = iv_mat3_mul(K2_new, K2_new, QAQ_lo, QAQ_hi)
    d2e_lo, d2e_hi = iv_mat3_vec(dn(C2_lo - K2M_hi), up(C2_hi - K2M_lo), e_lo, e_hi)
    K2Qz_lo, K2Qz_hi = iv_mat3_vec(K2_new, K2_new, Qz_lo, Qz_hi)
    B1Q1_lo, B1Q1_hi = iv_mat3_mul(twoB1_lo, twoB1_hi, Q1, Q1)
    b1e1_lo, b1e1_hi = iv_mat3_vec(B1Q1_lo, B1Q1_hi, e1_lo, e1_hi)
    tz2_lo = dn(dn(dn(z2_lo - K2Qz_hi) + d2e_lo) + b1e1_lo)
    tz2_hi = up(up(up(z2_hi - K2Qz_lo) + d2e_hi) + b1e1_hi)

    AQ1_lo, AQ1_hi = iv_mat3_mul(A_lo, A_hi, Q1, Q1)
    M1_mid = 0.5 * (AQ1_lo + AQ1_hi)
    sc1 = up(0.5 * up(e1_hi - e1_lo)) + 1e-300
    Q1_new = np.empty_like(Q1)
    for m in range(M):
        C = M1_mid[m] * sc1[m][None, :]
        order = np.argsort(-np.sum(C * C, axis=0))
        Q1_new[m], _ = np.linalg.qr(C[:, order])
    Q1inv_lo, Q1inv_hi = iv_inv3_orth(Q1_new)
    Q1AQ1_lo, Q1AQ1_hi = iv_mat3_mul(Q1inv_lo, Q1inv_hi, AQ1_lo, AQ1_hi)
    u1_lo, u1_hi = iv_mat3_vec(Q1inv_lo, Q1inv_hi, tz1_lo, tz1_hi)
    u2_lo, u2_hi = iv_mat3_vec(Q1AQ1_lo, Q1AQ1_hi, e1_lo, e1_hi)
    w1_lo, w1_hi = iv_mat3_vec(Q1inv_lo, Q1inv_hi, tz2_lo, tz2_hi)
    w2_lo, w2_hi = iv_mat3_vec(Q1AQ1_lo, Q1AQ1_hi, e2_lo, e2_hi)
    return (
        S_hat_new, Q_new, e_lo_new, e_hi_new,
        v1_hat_new, K1_new, Q1_new, dn(u1_lo + u2_lo), up(u1_hi + u2_hi),
        v2_hat_new, K2_new, dn(w1_lo + w2_lo), up(w1_hi + w2_hi),
    )


def build_chart_boxes(U_lo, U_hi, eta_arr):
    M = len(U_lo)
    Uc = 0.5 * (U_lo + U_hi)
    w_lo = -eta_arr
    w_hi = eta_arr
    m0 = eval_poly_t_f(MT6_NUM, MT6_DEN, Uc, 0)
    p0 = eval_poly_t_f(PT10_NUM, PT10_DEN, Uc, 0)
    vs_x = 0.6 * m0 - 0.8
    vs_y = 0.8 * m0 + 0.6
    vnorm = np.sqrt(vs_x * vs_x + vs_y * vs_y)
    vs_x /= vnorm
    vs_y /= vnorm
    vn_x = -vs_y
    vn_y = vs_x

    Q = np.zeros((M, 3, 3))
    Q[:, 0, 0] = vn_x
    Q[:, 0, 1] = vs_x
    Q[:, 1, 0] = vn_y
    Q[:, 1, 1] = vs_y
    Q[:, 2, 2] = 1.0
    S = np.column_stack([0.6 * Uc - 0.8 * p0, 0.8 * Uc + 0.6 * p0, np.full(M, 27.0)])

    dU_iv = (dn(U_lo - Uc), up(U_hi - Uc))
    U_iv = (U_lo, U_hi)
    w_iv = (w_lo, w_hi)
    dp_iv = eval_poly_t(DP_IV, U_iv)
    d2p_iv = eval_poly_t(D2P_IV, U_iv)
    dm_iv = eval_poly_t(DM_IV, U_iv)
    d2m_iv = eval_poly_t(D2M_IV, U_iv)
    m_iv = eval_poly_t(M_IV, U_iv)
    m_c_iv = eval_poly_t(M_IV, (Uc, Uc))
    p_c_iv = eval_poly_t(P_IV, (Uc, Uc))
    xc_iv = v_sub(v_mul(E35, (Uc, Uc)), v_mul(E45, p_c_iv))
    yc_iv = v_add(v_mul(E45, (Uc, Uc)), v_mul(E35, p_c_iv))
    err_x0 = (dn(xc_iv[0] - S[:, 0]), up(xc_iv[1] - S[:, 0]))
    err_y0 = (dn(yc_iv[0] - S[:, 1]), up(yc_iv[1] - S[:, 1]))
    one = (np.ones(M), np.ones(M))
    c_dU_x = v_sub(v_mul(E35, v_add(one, v_mul(dm_iv, w_iv))), v_mul(E45, dp_iv))
    c_dU_y = v_add(v_mul(E45, v_add(one, v_mul(dm_iv, w_iv))), v_mul(E35, dp_iv))
    c_w_x = v_sub(v_mul(E35, m_c_iv), E45)
    c_w_y = v_add(v_mul(E45, m_c_iv), E35)
    Qinv_lo, Qinv_hi = iv_inv3_orth(Q)
    el = np.zeros((M, 3))
    eh = np.zeros((M, 3))
    for row in (0, 1):
        q0 = (Qinv_lo[:, row, 0], Qinv_hi[:, row, 0])
        q1 = (Qinv_lo[:, row, 1], Qinv_hi[:, row, 1])
        tot = v_add(
            v_add(
                v_mul(v_add(v_mul(q0, c_dU_x), v_mul(q1, c_dU_y)), dU_iv),
                v_mul(v_add(v_mul(q0, c_w_x), v_mul(q1, c_w_y)), w_iv),
            ),
            v_add(v_mul(q0, err_x0), v_mul(q1, err_y0)),
        )
        el[:, row] = tot[0]
        eh[:, row] = tot[1]
    return S, Q, el, eh, (dp_iv, d2p_iv, m_iv, dm_iv, d2m_iv, m_c_iv, c_w_x, c_w_y, Qinv_lo, Qinv_hi, w_iv)


def init_v1_v2_chart(M, Q, aux, alpha_arr=None, k2_arr=None):
    dp_iv, d2p_iv, m_iv, dm_iv, d2m_iv, m_c_iv, c_w_x, c_w_y, Qinv_lo, Qinv_hi, w_iv = aux
    one = (np.ones(M), np.ones(M))
    al = np.full(M, ALPHA_N) if alpha_arr is None else alpha_arr
    k2 = np.full(M, K2_N) if k2_arr is None else k2_arr
    hp_iv = (-al, al)
    h2_iv = (-k2, k2)
    dur0 = v_add(one, v_mul(dm_iv, w_iv))
    dwr0 = dp_iv
    v1x_b = v_sub(v_mul(E35, dur0), v_mul(E45, dwr0))
    v1y_b = v_add(v_mul(E45, dur0), v_mul(E35, dwr0))
    v1_hat = np.column_stack([0.5 * (v1x_b[0] + v1x_b[1]), 0.5 * (v1y_b[0] + v1y_b[1]), np.zeros(M)])
    Q1 = Q.copy()
    dm_diff = v_sub(m_iv, m_c_iv)
    c_hp_x = v_add(c_w_x, v_mul(E35, dm_diff))
    c_hp_y = v_add(c_w_y, v_mul(E45, dm_diff))
    dv1x = (dn(v1x_b[0] - v1_hat[:, 0]), up(v1x_b[1] - v1_hat[:, 0]))
    dv1y = (dn(v1y_b[0] - v1_hat[:, 1]), up(v1y_b[1] - v1_hat[:, 1]))
    e1_lo = np.zeros((M, 3))
    e1_hi = np.zeros((M, 3))
    for row in (0, 1):
        q0 = (Qinv_lo[:, row, 0], Qinv_hi[:, row, 0])
        q1 = (Qinv_lo[:, row, 1], Qinv_hi[:, row, 1])
        tot = v_add(v_add(v_mul(q0, dv1x), v_mul(q1, dv1y)), v_mul(v_add(v_mul(q0, c_hp_x), v_mul(q1, c_hp_y)), hp_iv))
        e1_lo[:, row] = tot[0]
        e1_hi[:, row] = tot[1]

    d2ur0 = v_add(v_mul(d2m_iv, w_iv), v_scale(2.0, v_mul(dm_iv, hp_iv)))
    d2wr0 = d2p_iv
    v2x_b = v_sub(v_mul(E35, d2ur0), v_mul(E45, d2wr0))
    v2y_b = v_add(v_mul(E45, d2ur0), v_mul(E35, d2wr0))
    v2_hat = np.column_stack([0.5 * (v2x_b[0] + v2x_b[1]), 0.5 * (v2y_b[0] + v2y_b[1]), np.zeros(M)])
    dv2x = (dn(v2x_b[0] - v2_hat[:, 0]), up(v2x_b[1] - v2_hat[:, 0]))
    dv2y = (dn(v2y_b[0] - v2_hat[:, 1]), up(v2y_b[1] - v2_hat[:, 1]))
    e2_lo = np.zeros((M, 3))
    e2_hi = np.zeros((M, 3))
    for row in (0, 1):
        q0 = (Qinv_lo[:, row, 0], Qinv_hi[:, row, 0])
        q1 = (Qinv_lo[:, row, 1], Qinv_hi[:, row, 1])
        tot = v_add(v_add(v_mul(q0, dv2x), v_mul(q1, dv2y)), v_mul(v_add(v_mul(q0, c_hp_x), v_mul(q1, c_hp_y)), h2_iv))
        e2_lo[:, row] = tot[0]
        e2_hi[:, row] = tot[1]
    return v1_hat, Q1, e1_lo, e1_hi, v2_hat, e2_lo, e2_hi


def project_z27_crossing(s_1, q_1, el_1, eh_1, v1_1=None, k1_1=None, q1_1=None, e1l_1=None, e1h_1=None, v2_1=None, k2_1=None, e2l_1=None, e2h_1=None, t_base=0.0):
    """Exact centered 2D-in-z projection onto Sigma={z=27} with 2nd-order Taylor w_out & flow-canceled v1/v2!"""
    ql, qh = iv_mat3_vec(q_1, q_1, el_1, eh_1)
    y_lo = dn(s_1 + ql)
    y_hi = up(s_1 + qh)
    Bz_lo = min(float(y_lo[0, 2]), 27.0)
    Bz_hi = max(float(y_hi[0, 2]), 27.0)
    dz_max = s_up(max(abs(27.0 - y_lo[0, 2]), abs(27.0 - y_hi[0, 2])))

    fY = lorenz_rhs((y_lo[0, 0], y_hi[0, 0]), (y_lo[0, 1], y_hi[0, 1]), (Bz_lo, Bz_hi))
    assert fY[2][1] < -1.0, f"fz not negative at z=27: {fY[2]}"
    g1_0 = s_div(fY[0], fY[2])
    g2_0 = s_div(fY[1], fY[2])
    pad_x = s_up(1.3 * dz_max * s_abs(g1_0) + 1e-5)
    pad_y = s_up(1.3 * dz_max * s_abs(g2_0) + 1e-5)
    ok_pic = False
    for _ in range(10):
        Bx_lo = s_dn(y_lo[0, 0] - pad_x)
        Bx_hi = s_up(y_hi[0, 0] + pad_x)
        By_lo = s_dn(y_lo[0, 1] - pad_y)
        By_hi = s_up(y_hi[0, 1] + pad_y)
        fB = lorenz_rhs((Bx_lo, Bx_hi), (By_lo, By_hi), (Bz_lo, Bz_hi))
        assert fB[2][1] < -1.0, f"fz_B not negative: {fB[2]}"
        G1 = s_div(fB[0], fB[2])
        G2 = s_div(fB[1], fB[2])
        dx_b = s_up(dz_max * s_abs(G1))
        dy_b = s_up(dz_max * s_abs(G2))
        if s_dn(y_lo[0, 0] - dx_b) >= Bx_lo and s_up(y_hi[0, 0] + dx_b) <= Bx_hi and \
           s_dn(y_lo[0, 1] - dy_b) >= By_lo and s_up(y_hi[0, 1] + dy_b) <= By_hi:
            Bx_lo = s_dn(y_lo[0, 0] - dx_b)
            Bx_hi = s_up(y_hi[0, 0] + dx_b)
            By_lo = s_dn(y_lo[0, 1] - dy_b)
            By_hi = s_up(y_hi[0, 1] + dy_b)
            fB = lorenz_rhs((Bx_lo, Bx_hi), (By_lo, By_hi), (Bz_lo, Bz_hi))
            G1 = s_div(fB[0], fB[2])
            G2 = s_div(fB[1], fB[2])
            ok_pic = True
            break
        pad_x = s_up(max(pad_x * 2.0, dx_b * 1.4))
        pad_y = s_up(max(pad_y * 2.0, dy_b * 1.4))
    assert ok_pic, "z27 2D Picard failed"

    Wp_lo = np.eye(3)[None, :, :]
    Wp_hi = np.eye(3)[None, :, :]
    Wp_lo[0, 0, 2] = -G1[1]
    Wp_hi[0, 0, 2] = -G1[0]
    Wp_lo[0, 1, 2] = -G2[1]
    Wp_hi[0, 1, 2] = -G2[0]
    Wp_lo[0, 2, 2] = 0.0
    Wp_hi[0, 2, 2] = 0.0

    sb_vec = np.array([[s_1[0, 0], s_1[0, 1], s_1[0, 2] - 27.0]])
    p0_lo, p0_hi = iv_mat3_vec(Wp_lo, Wp_hi, sb_vec, sb_vec)
    Wq_lo, Wq_hi = iv_mat3_mul(Wp_lo, Wp_hi, q_1, q_1)
    pe_lo, pe_hi = iv_mat3_vec(Wq_lo, Wq_hi, el_1, eh_1)
    xc_lo = dn(p0_lo[0, 0] + pe_lo[0, 0])
    xc_hi = up(p0_hi[0, 0] + pe_hi[0, 0])
    yc_lo = dn(p0_lo[0, 1] + pe_lo[0, 1])
    yc_hi = up(p0_hi[0, 1] + pe_hi[0, 1])
    wr_mid = -0.8 * 0.5 * (xc_lo + xc_hi) + 0.6 * 0.5 * (yc_lo + yc_hi)
    sgn = 1.0 if wr_mid > 0 else -1.0

    Rf_lo = np.zeros((1, 3, 3))
    Rf_hi = np.zeros((1, 3, 3))
    c35 = E35 if sgn > 0 else (-E35[1], -E35[0])
    c45 = E45 if sgn > 0 else (-E45[1], -E45[0])
    Rf_lo[0, 0, 0], Rf_hi[0, 0, 0] = c35
    Rf_lo[0, 0, 1], Rf_hi[0, 0, 1] = c45
    Rf_lo[0, 1, 0], Rf_hi[0, 1, 0] = (-c45[1], -c45[0])
    Rf_lo[0, 1, 1], Rf_hi[0, 1, 1] = c35
    RW_lo, RW_hi = iv_mat3_mul(Rf_lo, Rf_hi, Wp_lo, Wp_hi)
    rw0_lo, rw0_hi = iv_mat3_vec(RW_lo, RW_hi, sb_vec, sb_vec)
    RWq_lo, RWq_hi = iv_mat3_mul(RW_lo, RW_hi, q_1, q_1)
    rwe_lo, rwe_hi = iv_mat3_vec(RWq_lo, RWq_hi, el_1, eh_1)
    ur_lo = dn(rw0_lo[0, 0] + rwe_lo[0, 0])
    ur_hi = up(rw0_hi[0, 0] + rwe_hi[0, 0])
    wr_lo = dn(rw0_lo[0, 1] + rwe_lo[0, 1])
    wr_hi = up(rw0_hi[0, 1] + rwe_hi[0, 1])
    assert wr_lo > 0.1, f"wr not positive after fold: {wr_lo}"

    u_c_est = 0.5 * (ur_lo + ur_hi)
    w_c_est = 0.5 * (wr_lo + wr_hi)
    for _ in range(6):
        pv = eval_poly_t_f(PT10_NUM, PT10_DEN, u_c_est, 0)
        dpv = eval_poly_t_f(PT10_NUM, PT10_DEN, u_c_est, 1)
        mv = eval_poly_t_f(MT6_NUM, MT6_DEN, u_c_est, 0)
        dmv = eval_poly_t_f(MT6_NUM, MT6_DEN, u_c_est, 1)
        u_c_est -= (u_c_est + mv * (w_c_est - pv) - 0.5 * (ur_lo + ur_hi)) / (1.0 + dmv * (w_c_est - pv) - mv * dpv)
    rad_u = s_up(up(ur_hi - ur_lo) + up(wr_hi - wr_lo) + 1e-6)
    Uo_iv = (np.array([dn(u_c_est - rad_u)]), np.array([up(u_c_est + rad_u)]))
    ok_inv = False
    for _ in range(5):
        pm_o = eval_poly_t(P_IV, (np.array([u_c_est]), np.array([u_c_est])))
        mm_o = eval_poly_t(M_IV, (np.array([u_c_est]), np.array([u_c_est])))
        Fm = v_sub(v_add((np.array([u_c_est]), np.array([u_c_est])), v_mul(mm_o, v_sub((np.array([wr_lo]), np.array([wr_hi])), pm_o))), (np.array([ur_lo]), np.array([ur_hi])))
        dF = v_sub(v_add((np.ones(1), np.ones(1)), v_mul(eval_poly_t(DM_IV, Uo_iv), v_sub((np.array([wr_lo]), np.array([wr_hi])), eval_poly_t(P_IV, Uo_iv)))), v_mul(eval_poly_t(M_IV, Uo_iv), eval_poly_t(DP_IV, Uo_iv)))
        assert dF[0][0] > 0.5
        N_o = v_sub((np.array([u_c_est]), np.array([u_c_est])), v_div(Fm, dF))
        if N_o[0][0] >= Uo_iv[0][0] and N_o[1][0] <= Uo_iv[1][0]:
            Uo_iv = N_o
            u_c_est = 0.5 * (Uo_iv[0][0] + Uo_iv[1][0])
            ok_inv = True
            break
        rad_u *= 4.0
        Uo_iv = (np.array([dn(u_c_est - rad_u)]), np.array([up(u_c_est + rad_u)]))
    assert ok_inv, "Chart inversion Newton failed"

    dp_mid = eval_poly_t_f(PT10_NUM, PT10_DEN, u_c_est, 1)
    L_lo = np.zeros((1, 3, 3))
    L_hi = np.zeros((1, 3, 3))
    L_lo[0, 0, 0] = -dp_mid
    L_hi[0, 0, 0] = -dp_mid
    L_lo[0, 0, 1] = 1.0
    L_hi[0, 0, 1] = 1.0
    LR_lo, LR_hi = iv_mat3_mul(L_lo, L_hi, Rf_lo, Rf_hi)

    # Exact 2nd-order Taylor in z around s_1 for H = c_x x + c_y y -> ultra-tight w_out!
    fS0 = lorenz_rhs((s_1[0, 0], s_1[0, 0]), (s_1[0, 1], s_1[0, 1]), (s_1[0, 2], s_1[0, 2]))
    G1s = s_div(fS0[0], fS0[2])
    G2s = s_div(fS0[1], fS0[2])
    WpS_lo = np.eye(3)[None, :, :]
    WpS_hi = np.eye(3)[None, :, :]
    WpS_lo[0, 0, 2] = -G1s[1]
    WpS_hi[0, 0, 2] = -G1s[0]
    WpS_lo[0, 1, 2] = -G2s[1]
    WpS_hi[0, 1, 2] = -G2s[0]
    WpS_lo[0, 2, 2] = 0.0
    WpS_hi[0, 2, 2] = 0.0
    LRWS_lo, LRWS_hi = iv_mat3_mul(LR_lo, LR_hi, WpS_lo, WpS_hi)
    l0_lo, l0_hi = iv_mat3_vec(LRWS_lo, LRWS_hi, sb_vec, sb_vec)
    LRWSq_lo, LRWSq_hi = iv_mat3_mul(LRWS_lo, LRWS_hi, q_1, q_1)
    le_lo, le_hi = iv_mat3_vec(LRWSq_lo, LRWSq_hi, el_1, eh_1)

    Bx_iv = (Bx_lo, Bx_hi)
    By_iv = (By_lo, By_hi)
    Bz_iv = (Bz_lo, Bz_hi)
    fz_iv = fB[2]
    DG11 = s_div(s_sub((-10.0, -10.0), s_mul(G1, By_iv)), fz_iv)
    DG12 = s_div(s_sub((10.0, 10.0), s_mul(G1, Bx_iv)), fz_iv)
    g1z = s_div(s_mul(BET, G1), fz_iv)
    DG21 = s_div(s_sub(s_sub((28.0, 28.0), Bz_iv), s_mul(G2, By_iv)), fz_iv)
    DG22 = s_div(s_sub((-1.0, -1.0), s_mul(G2, Bx_iv)), fz_iv)
    g2z = s_div(s_add(s_neg(Bx_iv), s_mul(BET, G2)), fz_iv)
    cx_i = (LR_lo[0, 0, 0], LR_hi[0, 0, 0])
    cy_i = (LR_lo[0, 0, 1], LR_hi[0, 0, 1])
    FxB = s_add(s_mul(cx_i, DG11), s_mul(cy_i, DG21))
    FyB = s_add(s_mul(cx_i, DG12), s_mul(cy_i, DG22))
    FzB = s_add(s_mul(cx_i, g1z), s_mul(cy_i, g2z))
    d2H = s_add(s_add(s_mul(G1, FxB), s_mul(G2, FyB)), FzB)
    gF_lo = np.zeros((1, 3, 3))
    gF_hi = np.zeros((1, 3, 3))
    gF_lo[0, 0, 0], gF_hi[0, 0, 0] = FxB
    gF_lo[0, 0, 1], gF_hi[0, 0, 1] = FyB
    gF_lo[0, 0, 2], gF_hi[0, 0, 2] = FzB
    gFQ_l, gFQ_h = iv_mat3_mul(gF_lo, gF_hi, q_1, q_1)
    dF_l, dF_h = iv_mat3_vec(gFQ_l, gFQ_h, el_1, eh_1)
    dz_iv = (s_dn(27.0 - y_hi[0, 2]), s_up(27.0 - y_lo[0, 2]))
    rem_lin = s_add(s_mul((dF_l[0, 0], dF_h[0, 0]), dz_iv), s_mul((0.5, 0.5), s_mul(d2H, s_mul(dz_iv, dz_iv))))
    lin_lo = dn(l0_lo[0, 0] + dn(le_lo[0, 0] + rem_lin[0]))
    lin_hi = up(l0_hi[0, 0] + up(le_hi[0, 0] + rem_lin[1]))

    p_uc = eval_poly_t(P_IV, (np.array([u_c_est]), np.array([u_c_est])))
    d2p_uo = eval_poly_t(D2P_IV, Uo_iv)
    du_o = (dn(Uo_iv[0][0] - u_c_est), up(Uo_iv[1][0] - u_c_est))
    quad_rem = s_mul((0.5, 0.5), s_mul((d2p_uo[0][0], d2p_uo[1][0]), s_mul(du_o, du_o)))
    num_w = s_sub(s_add((lin_lo, lin_hi), s_sub(s_mul((dp_mid, dp_mid), (u_c_est, u_c_est)), (p_uc[0][0], p_uc[1][0]))), quad_rem)
    m_uo = eval_poly_t(M_IV, Uo_iv)
    den_w = s_sub((1.0, 1.0), s_mul((dp_mid, dp_mid), (m_uo[0][0], m_uo[1][0])))
    w_out_iv = s_div(num_w, den_w)

    ur_tight_lo = dn(ur_lo - s_mul((m_uo[0][0], m_uo[1][0]), w_out_iv)[1])
    ur_tight_hi = up(ur_hi - s_mul((m_uo[0][0], m_uo[1][0]), w_out_iv)[0])
    u_out_iv = (max(Uo_iv[0][0], ur_tight_lo), min(Uo_iv[1][0], ur_tight_hi))
    assert u_out_iv[0] <= u_out_iv[1]
    Uo_iv = (np.array([u_out_iv[0]]), np.array([u_out_iv[1]]))

    tau_rem = s_div(dz_iv, fz_iv)
    tau_iv = (s_dn(t_base + tau_rem[0]), s_up(t_base + tau_rem[1]))

    if v1_1 is None:
        return u_out_iv, w_out_iv, tau_iv, sgn, (xc_lo, xc_hi), (yc_lo, yc_hi)

    # 1st variation g(z_0) = Wp(y_0) v1(0) with exact flow cancellation + 2D-in-z ODE dg/dz = DG g!
    DG_lo = np.zeros((1, 3, 3))
    DG_hi = np.zeros((1, 3, 3))
    DG_lo[0, 0, 0], DG_hi[0, 0, 0] = DG11
    DG_lo[0, 0, 1], DG_hi[0, 0, 1] = DG12
    DG_lo[0, 1, 0], DG_hi[0, 1, 0] = DG21
    DG_lo[0, 1, 1], DG_hi[0, 1, 1] = DG22

    fS_lo = np.array([[fS0[0][0], fS0[1][0], fS0[2][0]]])
    fS_hi = np.array([[fS0[0][1], fS0[1][1], fS0[2][1]]])
    a0 = float(v1_1[0, 2] / (0.5 * (fS_lo[0, 2] + fS_hi[0, 2])))
    v1r_lo = dn(v1_1 - (up(a0 * fS_hi) if a0 >= 0 else dn(a0 * fS_lo)))
    v1r_hi = up(v1_1 - (dn(a0 * fS_lo) if a0 >= 0 else up(a0 * fS_hi)))
    I3_1 = np.eye(3)[None, :, :]
    yx1, yy1, yz1 = lorenz_taylor_vec((y_lo[:, 0], y_hi[:, 0]), (y_lo[:, 1], y_hi[:, 1]), (y_lo[:, 2], y_hi[:, 2]), 1)
    vy1 = lorenz_var_taylor_vec(yx1, yy1, yz1, I3_1, I3_1, 1)
    DfY_lo = np.stack([vl[1][0] for vl in vy1], axis=1)
    DfY_hi = np.stack([vl[1][1] for vl in vy1], axis=1)
    DfQ_lo, DfQ_hi = iv_mat3_mul(DfY_lo, DfY_hi, q_1, q_1)
    if a0 >= 0:
        K1r_lo = dn(k1_1 - up(a0 * DfQ_hi))
        K1r_hi = up(k1_1 - dn(a0 * DfQ_lo))
    else:
        K1r_lo = dn(k1_1 - up(a0 * DfQ_lo))
        K1r_hi = up(k1_1 - dn(a0 * DfQ_hi))

    fY0 = lorenz_rhs((y_lo[0, 0], y_hi[0, 0]), (y_lo[0, 1], y_hi[0, 1]), (y_lo[0, 2], y_hi[0, 2]))
    WpY_lo = np.eye(3)[None, :, :]
    WpY_hi = np.eye(3)[None, :, :]
    WpY_lo[0, 2, 2] = 0.0
    WpY_hi[0, 2, 2] = 0.0
    for i in (0, 1):
        ri = s_div(fY0[i], fY0[2])
        WpY_lo[0, i, 2] = -ri[1]
        WpY_hi[0, i, 2] = -ri[0]

    g10l, g10h = iv_mat3_vec(WpY_lo, WpY_hi, v1r_lo, v1r_hi)
    Wk1l, Wk1h = iv_mat3_mul(WpY_lo, WpY_hi, K1r_lo, K1r_hi)
    g1kl, g1kh = iv_mat3_vec(Wk1l, Wk1h, el_1, eh_1)
    Wq1l, Wq1h = iv_mat3_mul(WpY_lo, WpY_hi, q1_1, q1_1)
    g1el, g1eh = iv_mat3_vec(Wq1l, Wq1h, e1l_1, e1h_1)
    g0_lo = dn(g10l + dn(g1kl + g1el))
    g0_hi = up(g10h + up(g1kh + g1eh))

    Mg = s_up(float(np.max(np.sum(np.maximum(np.abs(DG_lo), np.abs(DG_hi)), axis=2))) * (1.0 + 1e-13))
    dzMg = s_up(dz_max * Mg)
    assert dzMg < 0.7, f"dzMg too large: {dzMg}"
    g_max = float(np.max(np.maximum(np.abs(g0_lo), np.abs(g0_hi))))
    gr = s_up(s_up(dzMg / s_dn(1.0 - dzMg)) * g_max)
    gB_lo = dn(g0_lo - gr)
    gB_hi = up(g0_hi + gr)
    gB_lo[0, 2] = 0.0
    gB_hi[0, 2] = 0.0
    DGg_lo, DGg_hi = iv_mat3_vec(DG_lo, DG_hi, gB_lo, gB_hi)
    dg_rad = up(dz_max * np.maximum(np.abs(DGg_lo), np.abs(DGg_hi)))

    RWY_lo, RWY_hi = iv_mat3_mul(Rf_lo, Rf_hi, WpY_lo, WpY_hi)
    r10l, r10h = iv_mat3_vec(RWY_lo, RWY_hi, v1r_lo, v1r_hi)
    RWk1_lo, RWk1_hi = iv_mat3_mul(RWY_lo, RWY_hi, K1r_lo, K1r_hi)
    r1kl, r1kh = iv_mat3_vec(RWk1_lo, RWk1_hi, el_1, eh_1)
    RWq1_lo, RWq1_hi = iv_mat3_mul(RWY_lo, RWY_hi, q1_1, q1_1)
    r1el, r1eh = iv_mat3_vec(RWq1_lo, RWq1_hi, e1l_1, e1h_1)
    r1dl, r1dh = iv_mat3_vec(Rf_lo, Rf_hi, -dg_rad, dg_rad)
    dur1 = (dn(r10l[0, 0] + dn(r1kl[0, 0] + dn(r1el[0, 0] + r1dl[0, 0]))), up(r10h[0, 0] + up(r1kh[0, 0] + up(r1eh[0, 0] + r1dh[0, 0]))))
    dwr1 = (dn(r10l[0, 1] + dn(r1kl[0, 1] + dn(r1el[0, 1] + r1dl[0, 1]))), up(r10h[0, 1] + up(r1kh[0, 1] + up(r1eh[0, 1] + r1dh[0, 1]))))

    dp_uo = eval_poly_t(DP_IV, Uo_iv)
    dm_uo = eval_poly_t(DM_IV, Uo_iv)
    dp_u = (dp_uo[0][0], dp_uo[1][0])
    dm_u = (dm_uo[0][0], dm_uo[1][0])
    m_u = (m_uo[0][0], m_uo[1][0])
    det_phi = s_sub(s_add((1.0, 1.0), s_mul(dm_u, w_out_iv)), s_mul(m_u, dp_u))
    dU1 = s_div(s_sub(dur1, s_mul(m_u, dwr1)), det_phi)
    LRWY_lo, LRWY_hi = iv_mat3_mul(LR_lo, LR_hi, WpY_lo, WpY_hi)
    lw1_0l, lw1_0h = iv_mat3_vec(LRWY_lo, LRWY_hi, v1r_lo, v1r_hi)
    LRWk1_lo, LRWk1_hi = iv_mat3_mul(LRWY_lo, LRWY_hi, K1r_lo, K1r_hi)
    lw1_kl, lw1_kh = iv_mat3_vec(LRWk1_lo, LRWk1_hi, el_1, eh_1)
    LRWq1_lo, LRWq1_hi = iv_mat3_mul(LRWY_lo, LRWY_hi, q1_1, q1_1)
    lw1_el, lw1_eh = iv_mat3_vec(LRWq1_lo, LRWq1_hi, e1l_1, e1h_1)
    lw1_dl, lw1_dh = iv_mat3_vec(LR_lo, LR_hi, -dg_rad, dg_rad)
    lin_dw1 = (dn(lw1_0l[0, 0] + dn(lw1_kl[0, 0] + dn(lw1_el[0, 0] + lw1_dl[0, 0]))), up(lw1_0h[0, 0] + up(lw1_kh[0, 0] + up(lw1_eh[0, 0] + lw1_dh[0, 0]))))
    c_dU_corr = s_sub(dp_u, s_mul((dp_mid, dp_mid), s_add((1.0, 1.0), s_mul(dm_u, w_out_iv))))
    dw1 = s_div(s_sub(lin_dw1, s_mul(c_dU_corr, dU1)), den_w)
    assert dU1[0] > 0.0 or dU1[1] < 0.0, f"dU1 contains 0: {dU1}"
    abs_dU1 = (min(abs(dU1[0]), abs(dU1[1])), max(abs(dU1[0]), abs(dU1[1])))
    slope_hi = s_up(s_abs(dw1) / abs_dU1[0])

    # 2nd variation h2(z_0) with flow cancellation + exact 2D-in-z ODE dh2/dz = DG h2 + D^2 G[g,g]!
    k1r2_l, k1r2_h = iv_mat3_vec(K1r_lo, K1r_hi, el_1, eh_1)
    q1e1_l, q1e1_h = iv_mat3_vec(q1_1, q1_1, e1l_1, e1h_1)
    num_dtau = (dn(v1r_lo[0, 2] + dn(k1r2_l[0, 2] + q1e1_l[0, 2])), up(v1r_hi[0, 2] + up(k1r2_h[0, 2] + q1e1_h[0, 2])))
    dtau1 = s_neg(s_div(num_dtau, fY0[2]))
    tau1_0 = -a0
    tau1_iv = (s_dn(tau1_0 + dtau1[0]), s_up(tau1_0 + dtau1[1]))

    sx1, sy1, sz1 = lorenz_taylor_vec((s_1[:, 0], s_1[:, 0]), (s_1[:, 1], s_1[:, 1]), (s_1[:, 2], s_1[:, 2]), 1)
    vs1 = lorenz_var_taylor_vec(sx1, sy1, sz1, I3_1, I3_1, 1)
    DfS_lo = np.stack([vl[1][0] for vl in vs1], axis=1)
    DfS_hi = np.stack([vl[1][1] for vl in vs1], axis=1)
    DffS_lo, DffS_hi = iv_mat3_vec(DfS_lo, DfS_hi, fS_lo, fS_hi)
    fY_lo = np.array([[fY0[0][0], fY0[1][0], fY0[2][0]]])
    fY_hi = np.array([[fY0[0][1], fY0[1][1], fY0[2][1]]])
    Df2_lo, Df2_hi = iv_mat3_mul(DfY_lo, DfY_hi, DfY_lo, DfY_hi)
    Hf_lo = np.zeros((1, 3, 3))
    Hf_hi = np.zeros((1, 3, 3))
    Hf_lo[0, 1, 0], Hf_hi[0, 1, 0] = -fY_hi[0, 2], -fY_lo[0, 2]
    Hf_lo[0, 1, 2], Hf_hi[0, 1, 2] = -fY_hi[0, 0], -fY_lo[0, 0]
    Hf_lo[0, 2, 0], Hf_hi[0, 2, 0] = fY_lo[0, 1], fY_hi[0, 1]
    Hf_lo[0, 2, 1], Hf_hi[0, 2, 1] = fY_lo[0, 0], fY_hi[0, 0]
    JD_lo = dn(Df2_lo + Hf_lo)
    JD_hi = up(Df2_hi + Hf_hi)
    JDQ_lo, JDQ_hi = iv_mat3_mul(JD_lo, JD_hi, q_1, q_1)

    t1_0sq = s_mul((tau1_0, tau1_0), (tau1_0, tau1_0))
    Dfg_lo, Dfg_hi = iv_mat3_vec(DfY_lo, DfY_hi, g0_lo, g0_hi)
    two_t_Dfg_lo = np.zeros((1, 3))
    two_t_Dfg_hi = np.zeros((1, 3))
    for i in range(3):
        two_t_Dfg_lo[0, i], two_t_Dfg_hi[0, i] = s_mul((2.0, 2.0), s_mul(tau1_iv, (Dfg_lo[0, i], Dfg_hi[0, i])))
    jdqe_l, jdqe_h = iv_mat3_vec(JDQ_lo, JDQ_hi, el_1, eh_1)
    DffY_lo = dn(DffS_lo + jdqe_l)
    DffY_hi = up(DffS_hi + jdqe_h)
    fac_dt = s_div(s_mul((2.0, 2.0), (tau1_0, tau1_0)), fY0[2])
    Mdt_lo = np.zeros((1, 3, 3))
    Mdt_hi = np.zeros((1, 3, 3))
    for i in range(3):
        c_i = s_mul(fac_dt, (DffY_lo[0, i], DffY_hi[0, i]))
        for j in range(3):
            Mdt_lo[0, i, j], Mdt_hi[0, i, j] = s_mul(c_i, (K1r_lo[0, 2, j], K1r_hi[0, 2, j]))
    dtau_q = s_neg(s_div((dn(v1r_lo[0, 2] + q1e1_l[0, 2]), up(v1r_hi[0, 2] + q1e1_h[0, 2])), fY0[2]))
    dtau_rem_sq = s_add(s_mul(s_mul((2.0, 2.0), (tau1_0, tau1_0)), dtau_q), s_mul(dtau1, dtau1))
    rem_t_lo = np.zeros((1, 3))
    rem_t_hi = np.zeros((1, 3))
    for i in range(3):
        rem_t_lo[0, i], rem_t_hi[0, i] = s_neg(s_mul(dtau_rem_sq, (DffY_lo[0, i], DffY_hi[0, i])))

    u2b_lo = np.zeros((1, 3))
    u2b_hi = np.zeros((1, 3))
    for i in range(3):
        sub_i = s_sub((v2_1[0, i], v2_1[0, i]), s_mul(t1_0sq, (DffS_lo[0, i], DffS_hi[0, i])))
        u2b_lo[0, i], u2b_hi[0, i] = s_add(sub_i, s_add((two_t_Dfg_lo[0, i], two_t_Dfg_hi[0, i]), (rem_t_lo[0, i], rem_t_hi[0, i])))
    t1sqJDQ_lo = np.zeros((1, 3, 3))
    t1sqJDQ_hi = np.zeros((1, 3, 3))
    for i in range(3):
        for j in range(3):
            t1sqJDQ_lo[0, i, j], t1sqJDQ_hi[0, i, j] = s_mul(t1_0sq, (JDQ_lo[0, i, j], JDQ_hi[0, i, j]))
    K2tot_lo = dn(dn(k2_1 - t1sqJDQ_hi) + Mdt_lo)
    K2tot_hi = up(up(k2_1 - t1sqJDQ_lo) + Mdt_hi)

    b0 = float(0.5 * (u2b_lo[0, 2] + u2b_hi[0, 2]) / (0.5 * (fS_lo[0, 2] + fS_hi[0, 2])))
    v2t_lo = dn(u2b_lo - (up(b0 * fS_hi) if b0 >= 0 else dn(b0 * fS_lo)))
    v2t_hi = up(u2b_hi - (dn(b0 * fS_lo) if b0 >= 0 else up(b0 * fS_hi)))
    if b0 >= 0:
        K2r_lo = dn(K2tot_lo - up(b0 * DfQ_hi))
        K2r_hi = up(K2tot_hi - dn(b0 * DfQ_lo))
    else:
        K2r_lo = dn(K2tot_lo - up(b0 * DfQ_lo))
        K2r_hi = up(K2tot_hi - dn(b0 * DfQ_hi))

    h20l, h20h = iv_mat3_vec(WpY_lo, WpY_hi, v2t_lo, v2t_hi)
    Wk2l, Wk2h = iv_mat3_mul(WpY_lo, WpY_hi, K2r_lo, K2r_hi)
    h2kl, h2kh = iv_mat3_vec(Wk2l, Wk2h, el_1, eh_1)
    h2el, h2eh = iv_mat3_vec(Wq1l, Wq1h, e2l_1, e2h_1)
    h20_lo = dn(h20l + dn(h2kl + h2el))
    h20_hi = up(h20h + up(h2kh + h2eh))

    # Exact D^2_{x,y} G_i[g,g] = -(2(y gx + x gy)(DG_i g) + 2 gx gy G_i) / fz
    gx_iv = (gB_lo[0, 0], gB_hi[0, 0])
    gy_iv = (gB_lo[0, 1], gB_hi[0, 1])
    bp_iv = s_add(s_mul(By_iv, gx_iv), s_mul(Bx_iv, gy_iv))
    bpp_iv = s_mul((2.0, 2.0), s_mul(gx_iv, gy_iv))
    two_bp = s_mul((2.0, 2.0), bp_iv)
    D2G_lo = np.zeros((1, 3))
    D2G_hi = np.zeros((1, 3))
    for i, Gi in ((0, G1), (1, G2)):
        num_i = s_add(s_mul(two_bp, (DGg_lo[0, i], DGg_hi[0, i])), s_mul(bpp_iv, Gi))
        D2G_lo[0, i], D2G_hi[0, i] = s_neg(s_div(num_i, fz_iv))
    D2G_max = float(np.max(np.maximum(np.abs(D2G_lo), np.abs(D2G_hi))))
    h2_max = float(np.max(np.maximum(np.abs(h20_lo), np.abs(h20_hi))))
    h2r = s_up(s_up(dz_max * s_up(s_up(Mg * h2_max) + D2G_max)) / s_dn(1.0 - dzMg))
    h2B_lo = dn(h20_lo - h2r)
    h2B_hi = up(h20_hi + h2r)
    h2B_lo[0, 2] = 0.0
    h2B_hi[0, 2] = 0.0
    DGh2_lo, DGh2_hi = iv_mat3_vec(DG_lo, DG_hi, h2B_lo, h2B_hi)
    dh2_rad = up(dz_max * np.maximum(np.abs(dn(DGh2_lo + D2G_lo)), np.abs(up(DGh2_hi + D2G_hi))))

    g2_0l, g2_0h = iv_mat3_vec(RWY_lo, RWY_hi, v2t_lo, v2t_hi)
    RWk2_lo, RWk2_hi = iv_mat3_mul(RWY_lo, RWY_hi, K2r_lo, K2r_hi)
    g2_kl, g2_kh = iv_mat3_vec(RWk2_lo, RWk2_hi, el_1, eh_1)
    g2_el, g2_eh = iv_mat3_vec(RWq1_lo, RWq1_hi, e2l_1, e2h_1)
    g2_dl, g2_dh = iv_mat3_vec(Rf_lo, Rf_hi, -dh2_rad, dh2_rad)
    d2ur_out = (dn(g2_0l[0, 0] + dn(g2_kl[0, 0] + dn(g2_el[0, 0] + g2_dl[0, 0]))), up(g2_0h[0, 0] + up(g2_kh[0, 0] + up(g2_eh[0, 0] + g2_dh[0, 0]))))
    d2wr_out = (dn(g2_0l[0, 1] + dn(g2_kl[0, 1] + dn(g2_el[0, 1] + g2_dl[0, 1]))), up(g2_0h[0, 1] + up(g2_kh[0, 1] + up(g2_eh[0, 1] + g2_dh[0, 1]))))

    lw2_0l, lw2_0h = iv_mat3_vec(LRWY_lo, LRWY_hi, v2t_lo, v2t_hi)
    LRWk2_lo, LRWk2_hi = iv_mat3_mul(LRWY_lo, LRWY_hi, K2r_lo, K2r_hi)
    lw2_kl, lw2_kh = iv_mat3_vec(LRWk2_lo, LRWk2_hi, el_1, eh_1)
    lw2_el, lw2_eh = iv_mat3_vec(LRWq1_lo, LRWq1_hi, e2l_1, e2h_1)
    lw2_dl, lw2_dh = iv_mat3_vec(LR_lo, LR_hi, -dh2_rad, dh2_rad)
    lin_d2w = (dn(lw2_0l[0, 0] + dn(lw2_kl[0, 0] + dn(lw2_el[0, 0] + lw2_dl[0, 0]))), up(lw2_0h[0, 0] + up(lw2_kh[0, 0] + up(lw2_eh[0, 0] + lw2_dh[0, 0]))))

    d2p_u = (d2p_uo[0][0], d2p_uo[1][0])
    d2m_uo = eval_poly_t(D2M_IV, Uo_iv)
    d2m_u = (d2m_uo[0][0], d2m_uo[1][0])
    dU1_sq = s_mul(dU1, dU1)
    dmw = s_mul(dm_u, w_out_iv)
    one_dmw = s_add((1.0, 1.0), dmw)
    rhs_u = s_sub(d2ur_out, s_add(s_mul(s_mul(d2m_u, w_out_iv), dU1_sq), s_mul((2.0, 2.0), s_mul(dm_u, s_mul(dU1, dw1)))))
    rhs_w = s_sub(d2wr_out, s_mul(d2p_u, dU1_sq))
    d2U1 = s_div(s_sub(rhs_u, s_mul(m_u, rhs_w)), det_phi)
    d2w1_num = s_add(
        s_add(lin_d2w, s_add(s_mul(s_sub((dp_mid, dp_mid), dp_u), d2ur_out), s_mul(dmw, d2wr_out))),
        s_sub(
            s_mul(dp_u, s_add(s_mul(s_mul(d2m_u, w_out_iv), dU1_sq), s_mul((2.0, 2.0), s_mul(dm_u, s_mul(dU1, dw1))))),
            s_mul(one_dmw, s_mul(d2p_u, dU1_sq)),
        ),
    )
    d2w1 = s_div(d2w1_num, det_phi)
    dist_hi = s_up(s_abs(d2U1) / s_dn(abs_dU1[0] * abs_dU1[0]))
    num_c = s_sub(s_mul(d2w1, dU1), s_mul(dw1, d2U1))
    curv_hi = s_up(s_abs(num_c) / s_dn(abs_dU1[0] * abs_dU1[0] * abs_dU1[0]))
    dU1_sgn = 1.0 if dU1[0] > 0.0 else -1.0
    return u_out_iv, w_out_iv, tau_iv, abs_dU1, dist_hi, slope_hi, curv_hi, dU1_sgn


def project_x1_crossing(s_1, q_1, el_1, eh_1, v1_1, k1_1, q1_1, e1l_1, e1h_1, v2_1, k2_1, e2l_1, e2h_1, sgn_x, t_base):
    """Exact centered 2D-in-x projection onto {x = sgn_x * 1.0} with exact flow cancellation!"""
    x_tgt = sgn_x * 1.0
    ql, qh = iv_mat3_vec(q_1, q_1, el_1, eh_1)
    y_lo = dn(s_1 + ql)
    y_hi = up(s_1 + qh)
    Bx_lo = min(float(y_lo[0, 0]), x_tgt)
    Bx_hi = max(float(y_hi[0, 0]), x_tgt)
    dx_max = s_up(max(abs(x_tgt - y_lo[0, 0]), abs(x_tgt - y_hi[0, 0])))

    fY = lorenz_rhs((Bx_lo, Bx_hi), (y_lo[0, 1], y_hi[0, 1]), (y_lo[0, 2], y_hi[0, 2]))
    fx_out0 = -fY[0][1] if sgn_x < 0 else fY[0][0]
    assert fx_out0 > 2.0, f"fx not outward at x={x_tgt}: {fY[0]}"
    g1_0 = s_div(fY[1], fY[0])
    g2_0 = s_div(fY[2], fY[0])
    pad_y = s_up(1.3 * dx_max * s_abs(g1_0) + 1e-5)
    pad_z = s_up(1.3 * dx_max * s_abs(g2_0) + 1e-5)
    ok_pic = False
    for _ in range(10):
        By_lo = s_dn(y_lo[0, 1] - pad_y)
        By_hi = s_up(y_hi[0, 1] + pad_y)
        Bz_lo = s_dn(y_lo[0, 2] - pad_z)
        Bz_hi = s_up(y_hi[0, 2] + pad_z)
        fB = lorenz_rhs((Bx_lo, Bx_hi), (By_lo, By_hi), (Bz_lo, Bz_hi))
        fx_out = -fB[0][1] if sgn_x < 0 else fB[0][0]
        assert fx_out > 2.0, f"fx_B not outward: {fB[0]}"
        G1 = s_div(fB[1], fB[0])
        G2 = s_div(fB[2], fB[0])
        dy_b = s_up(dx_max * s_abs(G1))
        dz_b = s_up(dx_max * s_abs(G2))
        if s_dn(y_lo[0, 1] - dy_b) >= By_lo and s_up(y_hi[0, 1] + dy_b) <= By_hi and \
           s_dn(y_lo[0, 2] - dz_b) >= Bz_lo and s_up(y_hi[0, 2] + dz_b) <= Bz_hi:
            By_lo = s_dn(y_lo[0, 1] - dy_b)
            By_hi = s_up(y_hi[0, 1] + dy_b)
            Bz_lo = s_dn(y_lo[0, 2] - dz_b)
            Bz_hi = s_up(y_hi[0, 2] + dz_b)
            fB = lorenz_rhs((Bx_lo, Bx_hi), (By_lo, By_hi), (Bz_lo, Bz_hi))
            G1 = s_div(fB[1], fB[0])
            G2 = s_div(fB[2], fB[0])
            ok_pic = True
            break
        pad_y = s_up(max(pad_y * 2.0, dy_b * 1.4))
        pad_z = s_up(max(pad_z * 2.0, dz_b * 1.4))
    assert ok_pic, "x1 2D Picard failed"

    Wp_lo = np.eye(3)[None, :, :]
    Wp_hi = np.eye(3)[None, :, :]
    Wp_lo[0, 0, 0] = 0.0
    Wp_hi[0, 0, 0] = 0.0
    Wp_lo[0, 1, 0] = -G1[1]
    Wp_hi[0, 1, 0] = -G1[0]
    Wp_lo[0, 2, 0] = -G2[1]
    Wp_hi[0, 2, 0] = -G2[0]
    if sgn_x > 0:
        r1l = Wp_lo[0, 1, :].copy()
        r1h = Wp_hi[0, 1, :].copy()
        Wp_lo[0, 1, :] = -r1h
        Wp_hi[0, 1, :] = -r1l

    sb = np.array([[s_1[0, 0] - x_tgt, s_1[0, 1], s_1[0, 2]]])
    p0l, p0h = iv_mat3_vec(Wp_lo, Wp_hi, sb, sb)
    Wql, Wqh = iv_mat3_mul(Wp_lo, Wp_hi, q_1, q_1)
    pel, peh = iv_mat3_vec(Wql, Wqh, el_1, eh_1)
    zf_iv = (dn(p0l[0, 2] + pel[0, 2]), up(p0h[0, 2] + peh[0, 2]))
    zc = 0.5 * (zf_iv[0] + zf_iv[1])
    dq_mid = eval_poly_plain_f(QX1_NUM, QX1_DEN, zc, 1)
    L_lo = np.zeros((1, 3, 3))
    L_hi = np.zeros((1, 3, 3))
    L_lo[0, 0, 1] = 1.0
    L_hi[0, 0, 1] = 1.0
    L_lo[0, 0, 2] = -dq_mid
    L_hi[0, 0, 2] = -dq_mid

    # Exact 2nd-order Taylor in x for H = sgn_y * y - dq_mid * z -> ultra-tight w_x1!
    fS0 = lorenz_rhs((s_1[0, 0], s_1[0, 0]), (s_1[0, 1], s_1[0, 1]), (s_1[0, 2], s_1[0, 2]))
    G1s = s_div(fS0[1], fS0[0])
    G2s = s_div(fS0[2], fS0[0])
    WpS_lo = np.eye(3)[None, :, :]
    WpS_hi = np.eye(3)[None, :, :]
    WpS_lo[0, 0, 0] = 0.0
    WpS_hi[0, 0, 0] = 0.0
    WpS_lo[0, 1, 0] = -G1s[1]
    WpS_hi[0, 1, 0] = -G1s[0]
    WpS_lo[0, 2, 0] = -G2s[1]
    WpS_hi[0, 2, 0] = -G2s[0]
    if sgn_x > 0:
        r1l = WpS_lo[0, 1, :].copy()
        r1h = WpS_hi[0, 1, :].copy()
        WpS_lo[0, 1, :] = -r1h
        WpS_hi[0, 1, :] = -r1l
    LWS_l, LWS_h = iv_mat3_mul(L_lo, L_hi, WpS_lo, WpS_hi)
    l0l, l0h = iv_mat3_vec(LWS_l, LWS_h, sb, sb)
    LWSq_l, LWSq_h = iv_mat3_mul(LWS_l, LWS_h, q_1, q_1)
    lel, leh = iv_mat3_vec(LWSq_l, LWSq_h, el_1, eh_1)

    Bx_iv = (Bx_lo, Bx_hi)
    By_iv = (By_lo, By_hi)
    Bz_iv = (Bz_lo, Bz_hi)
    fx_iv = fB[0]
    DG11 = s_div(s_sub((-1.0, -1.0), s_mul((10.0, 10.0), G1)), fx_iv)
    DG12 = s_div(s_neg(Bx_iv), fx_iv)
    DG21 = s_div(s_sub(Bx_iv, s_mul((10.0, 10.0), G2)), fx_iv)
    DG22 = s_div(s_neg(BET), fx_iv)
    g1x = s_div(s_add(s_sub((28.0, 28.0), Bz_iv), s_mul((10.0, 10.0), G1)), fx_iv)
    g2x = s_div(s_add(By_iv, s_mul((10.0, 10.0), G2)), fx_iv)
    sy_iv = (-1.0, -1.0) if sgn_x > 0 else (1.0, 1.0)
    dq_i = (dq_mid, dq_mid)
    FxB = s_sub(s_mul(sy_iv, g1x), s_mul(dq_i, g2x))
    FyB = s_sub(s_mul(sy_iv, DG11), s_mul(dq_i, DG21))
    FzB = s_sub(s_mul(sy_iv, DG12), s_mul(dq_i, DG22))
    d2H = s_add(FxB, s_add(s_mul(G1, FyB), s_mul(G2, FzB)))
    gF_lo = np.zeros((1, 3, 3))
    gF_hi = np.zeros((1, 3, 3))
    gF_lo[0, 0, 0], gF_hi[0, 0, 0] = FxB
    gF_lo[0, 0, 1], gF_hi[0, 0, 1] = FyB
    gF_lo[0, 0, 2], gF_hi[0, 0, 2] = FzB
    gFQ_l, gFQ_h = iv_mat3_mul(gF_lo, gF_hi, q_1, q_1)
    dF_l, dF_h = iv_mat3_vec(gFQ_l, gFQ_h, el_1, eh_1)
    dx_x0 = (s_dn(x_tgt - y_hi[0, 0]), s_up(x_tgt - y_lo[0, 0]))
    rem_lin = s_add(s_mul((dF_l[0, 0], dF_h[0, 0]), dx_x0), s_mul((0.5, 0.5), s_mul(d2H, s_mul(dx_x0, dx_x0))))
    lin_y = (dn(l0l[0, 0] + dn(lel[0, 0] + rem_lin[0])), up(l0h[0, 0] + up(leh[0, 0] + rem_lin[1])))
    q_zc = eval_poly_plain(QX1_IV, (np.array([zc]), np.array([zc])))
    d2q_z = eval_poly_plain(D2QX1_IV, (np.array([zf_iv[0]]), np.array([zf_iv[1]])))
    dz_c = (dn(zf_iv[0] - zc), up(zf_iv[1] - zc))
    q_rem = s_mul((0.5, 0.5), s_mul((d2q_z[0][0], d2q_z[1][0]), s_mul(dz_c, dz_c)))
    w_x1 = s_sub(s_add(lin_y, s_sub(s_mul((dq_mid, dq_mid), (zc, zc)), (q_zc[0][0], q_zc[1][0]))), q_rem)

    tau_rem = s_div(dx_x0, fx_iv)
    tau_iv = (s_dn(t_base + tau_rem[0]), s_up(t_base + tau_rem[1]))

    # 1st variation g(x_0) = Wp(y_0) v1(0) with flow cancellation + 2D-in-x ODE dg/dx = DG g
    DG_lo = np.zeros((1, 3, 3))
    DG_hi = np.zeros((1, 3, 3))
    DG_lo[0, 1, 1], DG_hi[0, 1, 1] = DG11
    DG_lo[0, 1, 2], DG_hi[0, 1, 2] = DG12
    DG_lo[0, 2, 1], DG_hi[0, 2, 1] = DG21
    DG_lo[0, 2, 2], DG_hi[0, 2, 2] = DG22

    fS_lo = np.array([[fS0[0][0], fS0[1][0], fS0[2][0]]])
    fS_hi = np.array([[fS0[0][1], fS0[1][1], fS0[2][1]]])
    a0 = float(v1_1[0, 0] / (0.5 * (fS_lo[0, 0] + fS_hi[0, 0])))
    v1r_lo = dn(v1_1 - (up(a0 * fS_hi) if a0 >= 0 else dn(a0 * fS_lo)))
    v1r_hi = up(v1_1 - (dn(a0 * fS_lo) if a0 >= 0 else up(a0 * fS_hi)))
    I3_1 = np.eye(3)[None, :, :]
    yx1, yy1, yz1 = lorenz_taylor_vec((y_lo[:, 0], y_hi[:, 0]), (y_lo[:, 1], y_hi[:, 1]), (y_lo[:, 2], y_hi[:, 2]), 1)
    vy1 = lorenz_var_taylor_vec(yx1, yy1, yz1, I3_1, I3_1, 1)
    DfY_lo = np.stack([vl[1][0] for vl in vy1], axis=1)
    DfY_hi = np.stack([vl[1][1] for vl in vy1], axis=1)
    DfQ_lo, DfQ_hi = iv_mat3_mul(DfY_lo, DfY_hi, q_1, q_1)
    if a0 >= 0:
        K1r_lo = dn(k1_1 - up(a0 * DfQ_hi))
        K1r_hi = up(k1_1 - dn(a0 * DfQ_lo))
    else:
        K1r_lo = dn(k1_1 - up(a0 * DfQ_lo))
        K1r_hi = up(k1_1 - dn(a0 * DfQ_hi))

    fY0 = lorenz_rhs((y_lo[0, 0], y_hi[0, 0]), (y_lo[0, 1], y_hi[0, 1]), (y_lo[0, 2], y_hi[0, 2]))
    WpYu_lo = np.eye(3)[None, :, :]
    WpYu_hi = np.eye(3)[None, :, :]
    WpYu_lo[0, 0, 0] = 0.0
    WpYu_hi[0, 0, 0] = 0.0
    for i in (1, 2):
        ri = s_div(fY0[i], fY0[0])
        WpYu_lo[0, i, 0] = -ri[1]
        WpYu_hi[0, i, 0] = -ri[0]
    g10l, g10h = iv_mat3_vec(WpYu_lo, WpYu_hi, v1r_lo, v1r_hi)
    Wk1l, Wk1h = iv_mat3_mul(WpYu_lo, WpYu_hi, K1r_lo, K1r_hi)
    g1kl, g1kh = iv_mat3_vec(Wk1l, Wk1h, el_1, eh_1)
    Wq1l, Wq1h = iv_mat3_mul(WpYu_lo, WpYu_hi, q1_1, q1_1)
    g1el, g1eh = iv_mat3_vec(Wq1l, Wq1h, e1l_1, e1h_1)
    g0u_lo = dn(g10l + dn(g1kl + g1el))
    g0u_hi = up(g10h + up(g1kh + g1eh))

    Mg = s_up(float(np.max(np.sum(np.maximum(np.abs(DG_lo), np.abs(DG_hi)), axis=2))) * (1.0 + 1e-13))
    dxMg = s_up(dx_max * Mg)
    assert dxMg < 0.7, f"dxMg too large: {dxMg}"
    g_max = float(np.max(np.maximum(np.abs(g0u_lo), np.abs(g0u_hi))))
    gr = s_up(s_up(dxMg / s_dn(1.0 - dxMg)) * g_max)
    gB_lo = dn(g0u_lo - gr)
    gB_hi = up(g0u_hi + gr)
    gB_lo[0, 0] = 0.0
    gB_hi[0, 0] = 0.0
    DGg_lo, DGg_hi = iv_mat3_vec(DG_lo, DG_hi, gB_lo, gB_hi)
    dg_rad = up(dx_max * np.maximum(np.abs(DGg_lo), np.abs(DGg_hi)))
    dz1 = (dn(g0u_lo[0, 2] - dg_rad[0, 2]), up(g0u_hi[0, 2] + dg_rad[0, 2]))
    assert dz1[0] > 0.0 or dz1[1] < 0.0, f"dz1 contains 0: {dz1}"
    abs_dz1 = (min(abs(dz1[0]), abs(dz1[1])), max(abs(dz1[0]), abs(dz1[1])))

    WpYf_lo = WpYu_lo.copy()
    WpYf_hi = WpYu_hi.copy()
    if sgn_x > 0:
        r1l = WpYf_lo[0, 1, :].copy()
        r1h = WpYf_hi[0, 1, :].copy()
        WpYf_lo[0, 1, :] = -r1h
        WpYf_hi[0, 1, :] = -r1l
    LWYl, LWYh = iv_mat3_mul(L_lo, L_hi, WpYf_lo, WpYf_hi)
    lw10l, lw10h = iv_mat3_vec(LWYl, LWYh, v1r_lo, v1r_hi)
    LWk1l, LWk1h = iv_mat3_mul(LWYl, LWYh, K1r_lo, K1r_hi)
    lw1kl, lw1kh = iv_mat3_vec(LWk1l, LWk1h, el_1, eh_1)
    LWq1l, LWq1h = iv_mat3_mul(LWYl, LWYh, q1_1, q1_1)
    lw1el, lw1eh = iv_mat3_vec(LWq1l, LWq1h, e1l_1, e1h_1)
    lw1dl, lw1dh = iv_mat3_vec(L_lo, L_hi, -dg_rad, dg_rad)
    lin_dy1 = (dn(lw10l[0, 0] + dn(lw1kl[0, 0] + dn(lw1el[0, 0] + lw1dl[0, 0]))), up(lw10h[0, 0] + up(lw1kh[0, 0] + up(lw1eh[0, 0] + lw1dh[0, 0]))))
    dq_z = eval_poly_plain(DQX1_IV, (np.array([zf_iv[0]]), np.array([zf_iv[1]])))
    dw_x1_1 = s_sub(lin_dy1, s_mul(s_sub((dq_z[0][0], dq_z[1][0]), (dq_mid, dq_mid)), dz1))
    slope_x1 = s_up(s_abs(dw_x1_1) / abs_dz1[0])

    # 2nd variation h2(x_0) with flow cancellation + 2D-in-x ODE dh2/dx = DG h2 + D^2 G[g,g]
    k1r0_l, k1r0_h = iv_mat3_vec(K1r_lo, K1r_hi, el_1, eh_1)
    q1e1_l, q1e1_h = iv_mat3_vec(q1_1, q1_1, e1l_1, e1h_1)
    num_dtau = (dn(v1r_lo[0, 0] + dn(k1r0_l[0, 0] + q1e1_l[0, 0])), up(v1r_hi[0, 0] + up(k1r0_h[0, 0] + q1e1_h[0, 0])))
    dtau1 = s_neg(s_div(num_dtau, fY0[0]))
    tau1_0 = -a0
    tau1_iv = (s_dn(tau1_0 + dtau1[0]), s_up(tau1_0 + dtau1[1]))

    sx1, sy1, sz1 = lorenz_taylor_vec((s_1[:, 0], s_1[:, 0]), (s_1[:, 1], s_1[:, 1]), (s_1[:, 2], s_1[:, 2]), 1)
    vs1 = lorenz_var_taylor_vec(sx1, sy1, sz1, I3_1, I3_1, 1)
    DfS_lo = np.stack([vl[1][0] for vl in vs1], axis=1)
    DfS_hi = np.stack([vl[1][1] for vl in vs1], axis=1)
    DffS_lo, DffS_hi = iv_mat3_vec(DfS_lo, DfS_hi, fS_lo, fS_hi)
    fY_lo = np.array([[fY0[0][0], fY0[1][0], fY0[2][0]]])
    fY_hi = np.array([[fY0[0][1], fY0[1][1], fY0[2][1]]])
    Df2_lo, Df2_hi = iv_mat3_mul(DfY_lo, DfY_hi, DfY_lo, DfY_hi)
    Hf_lo = np.zeros((1, 3, 3))
    Hf_hi = np.zeros((1, 3, 3))
    Hf_lo[0, 1, 0], Hf_hi[0, 1, 0] = -fY_hi[0, 2], -fY_lo[0, 2]
    Hf_lo[0, 1, 2], Hf_hi[0, 1, 2] = -fY_hi[0, 0], -fY_lo[0, 0]
    Hf_lo[0, 2, 0], Hf_hi[0, 2, 0] = fY_lo[0, 1], fY_hi[0, 1]
    Hf_lo[0, 2, 1], Hf_hi[0, 2, 1] = fY_lo[0, 0], fY_hi[0, 0]
    JD_lo = dn(Df2_lo + Hf_lo)
    JD_hi = up(Df2_hi + Hf_hi)
    JDQ_lo, JDQ_hi = iv_mat3_mul(JD_lo, JD_hi, q_1, q_1)

    t1_0sq = s_mul((tau1_0, tau1_0), (tau1_0, tau1_0))
    Dfg_lo, Dfg_hi = iv_mat3_vec(DfY_lo, DfY_hi, g0u_lo, g0u_hi)
    two_t_Dfg_lo = np.zeros((1, 3))
    two_t_Dfg_hi = np.zeros((1, 3))
    for i in range(3):
        two_t_Dfg_lo[0, i], two_t_Dfg_hi[0, i] = s_mul((2.0, 2.0), s_mul(tau1_iv, (Dfg_lo[0, i], Dfg_hi[0, i])))
    jdqe_l, jdqe_h = iv_mat3_vec(JDQ_lo, JDQ_hi, el_1, eh_1)
    DffY_lo = dn(DffS_lo + jdqe_l)
    DffY_hi = up(DffS_hi + jdqe_h)
    fac_dt = s_div(s_mul((2.0, 2.0), (tau1_0, tau1_0)), fY0[0])
    Mdt_lo = np.zeros((1, 3, 3))
    Mdt_hi = np.zeros((1, 3, 3))
    for i in range(3):
        c_i = s_mul(fac_dt, (DffY_lo[0, i], DffY_hi[0, i]))
        for j in range(3):
            Mdt_lo[0, i, j], Mdt_hi[0, i, j] = s_mul(c_i, (K1r_lo[0, 0, j], K1r_hi[0, 0, j]))
    dtau_q = s_neg(s_div((dn(v1r_lo[0, 0] + q1e1_l[0, 0]), up(v1r_hi[0, 0] + q1e1_h[0, 0])), fY0[0]))
    dtau_rem_sq = s_add(s_mul(s_mul((2.0, 2.0), (tau1_0, tau1_0)), dtau_q), s_mul(dtau1, dtau1))
    rem_t_lo = np.zeros((1, 3))
    rem_t_hi = np.zeros((1, 3))
    for i in range(3):
        rem_t_lo[0, i], rem_t_hi[0, i] = s_neg(s_mul(dtau_rem_sq, (DffY_lo[0, i], DffY_hi[0, i])))

    u2b_lo = np.zeros((1, 3))
    u2b_hi = np.zeros((1, 3))
    for i in range(3):
        sub_i = s_sub((v2_1[0, i], v2_1[0, i]), s_mul(t1_0sq, (DffS_lo[0, i], DffS_hi[0, i])))
        u2b_lo[0, i], u2b_hi[0, i] = s_add(sub_i, s_add((two_t_Dfg_lo[0, i], two_t_Dfg_hi[0, i]), (rem_t_lo[0, i], rem_t_hi[0, i])))
    t1sqJDQ_lo = np.zeros((1, 3, 3))
    t1sqJDQ_hi = np.zeros((1, 3, 3))
    for i in range(3):
        for j in range(3):
            t1sqJDQ_lo[0, i, j], t1sqJDQ_hi[0, i, j] = s_mul(t1_0sq, (JDQ_lo[0, i, j], JDQ_hi[0, i, j]))
    K2tot_lo = dn(dn(k2_1 - t1sqJDQ_hi) + Mdt_lo)
    K2tot_hi = up(up(k2_1 - t1sqJDQ_lo) + Mdt_hi)

    b0 = float(0.5 * (u2b_lo[0, 0] + u2b_hi[0, 0]) / (0.5 * (fS_lo[0, 0] + fS_hi[0, 0])))
    v2t_lo = dn(u2b_lo - (up(b0 * fS_hi) if b0 >= 0 else dn(b0 * fS_lo)))
    v2t_hi = up(u2b_hi - (dn(b0 * fS_lo) if b0 >= 0 else up(b0 * fS_hi)))
    if b0 >= 0:
        K2r_lo = dn(K2tot_lo - up(b0 * DfQ_hi))
        K2r_hi = up(K2tot_hi - dn(b0 * DfQ_lo))
    else:
        K2r_lo = dn(K2tot_lo - up(b0 * DfQ_lo))
        K2r_hi = up(K2tot_hi - dn(b0 * DfQ_hi))

    h20l, h20h = iv_mat3_vec(WpYu_lo, WpYu_hi, v2t_lo, v2t_hi)
    Wk2l, Wk2h = iv_mat3_mul(WpYu_lo, WpYu_hi, K2r_lo, K2r_hi)
    h2kl, h2kh = iv_mat3_vec(Wk2l, Wk2h, el_1, eh_1)
    h2el, h2eh = iv_mat3_vec(Wq1l, Wq1h, e2l_1, e2h_1)
    h20u_lo = dn(h20l + dn(h2kl + h2el))
    h20u_hi = up(h20h + up(h2kh + h2eh))

    c2g = s_div(s_mul((-20.0, -20.0), (gB_lo[0, 1], gB_hi[0, 1])), fx_iv)
    D2G_lo = np.zeros((1, 3))
    D2G_hi = np.zeros((1, 3))
    for i in (1, 2):
        D2G_lo[0, i], D2G_hi[0, i] = s_mul(c2g, (DGg_lo[0, i], DGg_hi[0, i]))
    D2G_max = float(np.max(np.maximum(np.abs(D2G_lo), np.abs(D2G_hi))))
    h2_max = float(np.max(np.maximum(np.abs(h20u_lo), np.abs(h20u_hi))))
    h2r = s_up(s_up(dx_max * s_up(s_up(Mg * h2_max) + D2G_max)) / s_dn(1.0 - dxMg))
    h2B_lo = dn(h20u_lo - h2r)
    h2B_hi = up(h20u_hi + h2r)
    h2B_lo[0, 0] = 0.0
    h2B_hi[0, 0] = 0.0
    DGh2_lo, DGh2_hi = iv_mat3_vec(DG_lo, DG_hi, h2B_lo, h2B_hi)
    dh2_rad = up(dx_max * np.maximum(np.abs(dn(DGh2_lo + D2G_lo)), np.abs(up(DGh2_hi + D2G_hi))))
    dz2 = (dn(h20u_lo[0, 2] - dh2_rad[0, 2]), up(h20u_hi[0, 2] + dh2_rad[0, 2]))
    dist1 = s_up(s_abs(dz2) / s_dn(abs_dz1[0] * abs_dz1[0]))

    lw20l, lw20h = iv_mat3_vec(LWYl, LWYh, v2t_lo, v2t_hi)
    LWk2l, LWk2h = iv_mat3_mul(LWYl, LWYh, K2r_lo, K2r_hi)
    lw2kl, lw2kh = iv_mat3_vec(LWk2l, LWk2h, el_1, eh_1)
    lw2el, lw2eh = iv_mat3_vec(LWq1l, LWq1h, e2l_1, e2h_1)
    lw2dl, lw2dh = iv_mat3_vec(L_lo, L_hi, -dh2_rad, dh2_rad)
    lin_d2y = (dn(lw20l[0, 0] + dn(lw2kl[0, 0] + dn(lw2el[0, 0] + lw2dl[0, 0]))), up(lw20h[0, 0] + up(lw2kh[0, 0] + up(lw2eh[0, 0] + lw2dh[0, 0]))))
    d2w_x1 = s_sub(s_add(lin_d2y, s_mul(s_sub((dq_mid, dq_mid), (dq_z[0][0], dq_z[1][0])), dz2)), s_mul((d2q_z[0][0], d2q_z[1][0]), s_mul(dz1, dz1)))
    num_cx = s_sub(s_mul(d2w_x1, dz1), s_mul(dw_x1_1, dz2))
    curv_x1 = s_up(s_abs(num_cx) / s_dn(abs_dz1[0] * abs_dz1[0] * abs_dz1[0]))
    return zf_iv, w_x1, tau_iv, abs_dz1, dist1, slope_x1, curv_x1


# ==============================================================================
# STAGE 1: Certify Period-2 Markov Orbit {p_a, p_b} via 4D Interval Krawczyk
# ==============================================================================
def certify_stage1():
    t0 = time.time()
    pa_hat = np.array([-3.356413146075, 0.362705403838])
    pb_hat = np.array([-1.434586880185, 3.008913504782])

    def return_with_J_init(S, Q, el, eh, h_f=0.008):
        J_hat = np.eye(3)[None, :, :].copy()
        Qv = np.eye(3)[None, :, :].copy()
        Evl = np.zeros((1, 3, 3))
        Evh = np.zeros((1, 3, 3))
        seen_below = False; armed = False; t = 0.0
        for _ in range(300):
            ql, qh = iv_mat3_vec(Q, Q, el, eh)
            zl = dn(S[0, 2] + ql[0, 2]); zh = up(S[0, 2] + qh[0, 2])
            if not seen_below:
                if zh < 26.5: seen_below = True
            elif zl >= 27.0:
                armed = True
                Sp, Qp, elp, ehp = S.copy(), Q.copy(), el.copy(), eh.copy()
                Jhp, Qvp, Evlp, Evhp = J_hat.copy(), Qv.copy(), Evl.copy(), Evh.copy()
                tp = t
            Sn, Qn, eln, ehn, Al, Ah = step_pos_only(S, Q, el, eh, h_f)[:6]
            AJhl, AJhh = iv_mat3_mul(Al, Ah, J_hat, J_hat)
            J_hat_n = 0.5 * (AJhl + AJhh)
            AQvl, AQvh = iv_mat3_mul(Al, Ah, Qv, Qv)
            Mv = 0.5 * (AQvl + AQvh)
            scv = np.max(up(0.5 * up(Evh - Evl)), axis=2) + 1e-300
            Qv_n = np.empty_like(Qv)
            C = Mv[0] * scv[0][None, :]
            Qv_n[0], _ = np.linalg.qr(C[:, np.argsort(-np.sum(C * C, axis=0))])
            Qvinvl, Qvinvh = iv_inv3_orth(Qv_n)
            vt1l, vt1h = iv_mat3_mul(Qvinvl, Qvinvh, dn(AJhl - J_hat_n), up(AJhh - J_hat_n))
            QAQvl, QAQvh = iv_mat3_mul(Qvinvl, Qvinvh, AQvl, AQvh)
            vt2l, vt2h = iv_mat3_mul(QAQvl, QAQvh, Evl, Evh)
            S, Q, el, eh, J_hat, Qv, Evl, Evh = Sn, Qn, eln, ehn, J_hat_n, Qv_n, dn(vt1l + vt2l), up(vt1h + vt2h)
            t += h_f
            ql2, qh2 = iv_mat3_vec(Q, Q, el, eh)
            if armed and up(S[0, 2] + qh2[0, 2]) < 27.0:
                sc, qc, elc, ehc, jhc, qvc, evlc, evhc = Sp, Qp, elp, ehp, Jhp, Qvp, Evlp, Evhp
                dt_t = 0.5 * (t - tp); ts = 0.0
                for _ in range(12):
                    st, qt, elt, eht, al, ah = step_pos_only(sc, qc, elc, ehc, dt_t)[:6]
                    qlt, _ = iv_mat3_vec(qt, qt, elt, eht)
                    if dn(st[0, 2] + qlt[0, 2]) >= 27.0:
                        ajl, ajh = iv_mat3_mul(al, ah, jhc, jhc)
                        jhn = 0.5 * (ajl + ajh)
                        aqvl, aqvh = iv_mat3_mul(al, ah, qvc, qvc)
                        qvn = np.linalg.qr(0.5 * (aqvl[0] + aqvh[0]))[0][None, :, :]
                        qvil, qvih = iv_inv3_orth(qvn)
                        t1l, t1h = iv_mat3_mul(qvil, qvih, dn(ajl - jhn), up(ajh - jhn))
                        qq_l, qq_h = iv_mat3_mul(qvil, qvih, aqvl, aqvh)
                        t2l, t2h = iv_mat3_mul(qq_l, qq_h, evlc, evhc)
                        sc, qc, elc, ehc, jhc, qvc, evlc, evhc = st, qt, elt, eht, jhn, qvn, dn(t1l + t2l), up(t1h + t2h)
                        ts += dt_t
                    dt_t *= 0.5
                u_o, w_o, tau_o, sgn, xc, yc = project_z27_crossing(sc, qc, elc, ehc, t_base=tp + ts)
                ql, qh = iv_mat3_vec(qc, qc, elc, ehc)
                ylo = dn(sc + ql); yhi = up(sc + qh)
                fz0 = s_sub(s_mul((ylo[0, 0], yhi[0, 0]), (ylo[0, 1], yhi[0, 1])), s_mul(BET, (ylo[0, 2], yhi[0, 2])))
                dtc = s_up((yhi[0, 2] - 27.0) / (-fz0[1]) * 1.2 + 1e-9)
                fY = lorenz_rhs((ylo[0, 0], yhi[0, 0]), (ylo[0, 1], yhi[0, 1]), (ylo[0, 2], yhi[0, 2]))
                fa = np.array([max(abs(c[0]), abs(c[1])) for c in fY])
                rad = up(2 * up(dtc * fa) + 120 * up(dtc * dtc * max(np.max(fa), 1.0)) + 1e-9)
                for _ in range(6):
                    Bl = dn(ylo[0] - rad); Bh = up(yhi[0] + rad)
                    fB = lorenz_rhs((Bl[0], Bh[0]), (Bl[1], Bh[1]), (Bl[2], Bh[2]))
                    fBl = np.array([c[0] for c in fB]); fBh = np.array([c[1] for c in fB])
                    rl = dn(ylo[0] + np.minimum(0.0, dn(dtc * fBl))); rh = up(yhi[0] + np.maximum(0.0, up(dtc * fBh)))
                    if np.all(rl >= Bl) and np.all(rh <= Bh): Bl, Bh = rl, rh; break
                    rad = up(rad * 2.0)
                qel_j, qeh_j = iv_mat3_mul(qvc, qvc, evlc, evhc)
                Jcl = dn(jhc + qel_j); Jch = up(jhc + qeh_j)
                I3_1 = np.eye(3)[None, :, :]
                bx1, by1, bz1 = lorenz_taylor_vec((Bl[0:1], Bh[0:1]), (Bl[1:2], Bh[1:2]), (Bl[2:3], Bh[2:3]), 1)
                vb1 = lorenz_var_taylor_vec(bx1, by1, bz1, I3_1, I3_1, 1)
                Minf = s_up(float(np.max(np.sum(np.stack([np.maximum(np.abs(vl[1][0]), np.abs(vl[1][1])) for vl in vb1], axis=1), axis=2))) * (1.0 + 1e-13))
                vr = s_up(s_up(dtc * Minf) / s_dn(1.0 - s_up(dtc * Minf)))
                Jfl, Jfh = iv_mat3_mul(dn(I3_1 - vr), up(I3_1 + vr), Jcl, Jch)
                DPl = np.zeros((2, 2)); DPh = np.zeros((2, 2))
                for i in (0, 1):
                    r_i = s_div((fBl[i], fBh[i]), (fBl[2], fBh[2]))
                    for j in (0, 1):
                        val = s_sub((Jfl[0, i, j], Jfh[0, i, j]), s_mul(r_i, (Jfl[0, 2, j], Jfh[0, 2, j])))
                        if sgn < 0: val = (-val[1], -val[0])
                        DPl[i, j], DPh[i, j] = val
                return (xc if sgn > 0 else (-xc[1], -xc[0])), (yc if sgn > 0 else (-yc[1], -yc[0])), DPl, DPh, u_o, w_o, sgn
        assert False, "Period-2 return failed"

    def return_with_J(xy_center, rad_xy, h_f=0.008):
        S = np.array([[xy_center[0], xy_center[1], 27.0]])
        Q = np.eye(3)[None, :, :].copy()
        el = np.array([[-rad_xy, -rad_xy, 0.0]])
        eh = np.array([[rad_xy, rad_xy, 0.0]])
        return return_with_J_init(S, Q, el, eh, h_f=h_f)

    r_kraw = 1e-6
    xa0, ya0, _, _, _, _, sgn_a = return_with_J(pa_hat, 0.0)
    xb0, yb0, _, _, _, _, sgn_b = return_with_J(pb_hat, 0.0)
    assert sgn_a > 0 and sgn_b < 0
    _, _, DPa_l, DPa_h, _, _, _ = return_with_J(pa_hat, r_kraw)
    _, _, DPb_l, DPb_h, _, _, _ = return_with_J(pb_hat, r_kraw)

    F_l = np.array([s_dn(xa0[0] - pb_hat[0]), s_dn(ya0[0] - pb_hat[1]), s_dn(xb0[0] - pa_hat[0]), s_dn(yb0[0] - pa_hat[1])])
    F_h = np.array([s_up(xa0[1] - pb_hat[0]), s_up(ya0[1] - pb_hat[1]), s_up(xb0[1] - pa_hat[0]), s_up(yb0[1] - pa_hat[1])])
    DF_l = np.zeros((4, 4)); DF_h = np.zeros((4, 4))
    DF_l[:2, :2], DF_h[:2, :2] = DPa_l, DPa_h
    DF_l[2:, 2:], DF_h[2:, 2:] = DPb_l, DPb_h
    DF_l[:2, 2:] = -np.eye(2); DF_h[:2, 2:] = -np.eye(2)
    DF_l[2:, :2] = -np.eye(2); DF_h[2:, :2] = -np.eye(2)
    C_inv = np.linalg.inv(0.5 * (DF_l + DF_h))

    res_max = 0.0
    for i in range(4):
        s_iv = (0.0, 0.0)
        for j in range(4):
            s_iv = s_add(s_iv, s_mul((C_inv[i, j], C_inv[i, j]), (F_l[j], F_h[j])))
        res_max = max(res_max, s_abs(s_iv))
    contr_max = 0.0
    for i in range(4):
        row_sum = 0.0
        for j in range(4):
            s_iv = (0.0, 0.0)
            for k in range(4):
                s_iv = s_add(s_iv, s_mul((C_inv[i, k], C_inv[i, k]), (DF_l[k, j], DF_h[k, j])))
            s_iv = s_sub((1.0, 1.0), s_iv) if i == j else s_neg(s_iv)
            row_sum = s_up(row_sum + s_abs(s_iv))
        contr_max = max(contr_max, row_sum)
    kraw_rad = s_up(res_max + s_up(contr_max * r_kraw))
    assert contr_max < 0.1 and kraw_rad < r_kraw

    def xy_box_to_Uw(xy_c, r):
        x_iv = (s_dn(xy_c[0] - r), s_up(xy_c[0] + r))
        y_iv = (s_dn(xy_c[1] - r), s_up(xy_c[1] + r))
        ur = s_add(s_mul(E35, x_iv), s_mul(E45, y_iv))
        wr = s_sub(s_mul(E35, y_iv), s_mul(E45, x_iv))
        uc = 0.5 * (ur[0] + ur[1]); wc = 0.5 * (wr[0] + wr[1])
        for _ in range(6):
            pv = eval_poly_t_f(PT10_NUM, PT10_DEN, uc, 0); dpv = eval_poly_t_f(PT10_NUM, PT10_DEN, uc, 1)
            mv = eval_poly_t_f(MT6_NUM, MT6_DEN, uc, 0); dmv = eval_poly_t_f(MT6_NUM, MT6_DEN, uc, 1)
            uc -= (uc + mv * (wc - pv) - 0.5 * (ur[0] + ur[1])) / (1.0 + dmv * (wc - pv) - mv * dpv)
        ru = s_up(up(ur[1] - ur[0]) + up(wr[1] - wr[0]) + 1e-8)
        Ub = (np.array([dn(uc - ru)]), np.array([up(uc + ru)]))
        for _ in range(3):
            pm = eval_poly_t(P_IV, (np.array([uc]), np.array([uc])))
            mm = eval_poly_t(M_IV, (np.array([uc]), np.array([uc])))
            Fm = v_sub(v_add((np.array([uc]), np.array([uc])), v_mul(mm, v_sub((np.array([wr[0]]), np.array([wr[1]])), pm))), (np.array([ur[0]]), np.array([ur[1]])))
            dF = v_sub(v_add((np.ones(1), np.ones(1)), v_mul(eval_poly_t(DM_IV, Ub), v_sub((np.array([wr[0]]), np.array([wr[1]])), eval_poly_t(P_IV, Ub)))), v_mul(eval_poly_t(M_IV, Ub), eval_poly_t(DP_IV, Ub)))
            No = v_sub((np.array([uc]), np.array([uc])), v_div(Fm, dF))
            assert No[0][0] >= Ub[0][0] and No[1][0] <= Ub[1][0]
            Ub = No; uc = 0.5 * (Ub[0][0] + Ub[1][0])
        p_u = eval_poly_t(P_IV, Ub)
        w_iv = s_sub(wr, (p_u[0][0], p_u[1][0]))
        return (Ub[0][0], Ub[1][0]), w_iv

    aU_iv, aw_iv = xy_box_to_Uw(pa_hat, kraw_rad)
    bU_iv, bw_iv = xy_box_to_Uw(pb_hat, kraw_rad)

    # Rigorous certification of backward stable-cone slope |dU/dw| <= beta_s on
    # R_a = [aU - r_s, aU + r_s] x [-ETA_N, ETA_N] and R_b = [bU - r_s, bU + r_s] x [-ETA_N, ETA_N]
    def iv_mat2_mul(Al, Ah, Bl, Bh):
        Cl = np.zeros((2, 2)); Ch = np.zeros((2, 2))
        for i in (0, 1):
            for j in (0, 1):
                s_iv = (0.0, 0.0)
                for k in (0, 1):
                    s_iv = s_add(s_iv, s_mul((Al[i, k], Ah[i, k]), (Bl[k, j], Bh[k, j])))
                Cl[i, j], Ch[i, j] = s_iv
        return Cl, Ch

    def chart_dPhi_iv(U_iv, w_iv):
        U_a = (np.array([U_iv[0]]), np.array([U_iv[1]]))
        dp_u = eval_poly_t(DP_IV, U_a); dp_iv = (dp_u[0][0], dp_u[1][0])
        m_u = eval_poly_t(M_IV, U_a); m_iv = (m_u[0][0], m_u[1][0])
        dm_u = eval_poly_t(DM_IV, U_a); dm_iv = (dm_u[0][0], dm_u[1][0])
        # J_uw = [[1 + dm*w, m], [dp, 1]]; DPhi = R_rot @ J_uw
        a11 = s_add((1.0, 1.0), s_mul(dm_iv, w_iv))
        Jl = np.array([[a11[0], m_iv[0]], [dp_iv[0], 1.0]])
        Jh = np.array([[a11[1], m_iv[1]], [dp_iv[1], 1.0]])
        Rl = np.array([[E35[0], -E45[1]], [E45[0], E35[0]]])
        Rh = np.array([[E35[1], -E45[0]], [E45[1], E35[1]]])
        return iv_mat2_mul(Rl, Rh, Jl, Jh)

    def chart_dPhi_inv_iv(U_iv, w_iv):
        U_a = (np.array([U_iv[0]]), np.array([U_iv[1]]))
        dp_u = eval_poly_t(DP_IV, U_a); dp_iv = (dp_u[0][0], dp_u[1][0])
        m_u = eval_poly_t(M_IV, U_a); m_iv = (m_u[0][0], m_u[1][0])
        dm_u = eval_poly_t(DM_IV, U_a); dm_iv = (dm_u[0][0], dm_u[1][0])
        a11 = s_add((1.0, 1.0), s_mul(dm_iv, w_iv))
        det = s_sub(a11, s_mul(m_iv, dp_iv))
        assert det[0] > 0.5
        # J_uw^{-1} = (1/det) * [[1, -m], [-dp, a11]]
        i00 = s_div((1.0, 1.0), det); i01 = s_div(s_neg(m_iv), det)
        i10 = s_div(s_neg(dp_iv), det); i11 = s_div(a11, det)
        Il = np.array([[i00[0], i01[0]], [i10[0], i11[0]]])
        Ih = np.array([[i00[1], i01[1]], [i10[1], i11[1]]])
        Ril = np.array([[E35[0], E45[0]], [-E45[1], E35[0]]])
        Rih = np.array([[E35[1], E45[1]], [-E45[0], E35[1]]])
        return iv_mat2_mul(Il, Ih, Ril, Rih)

    r_s = 2.0e-5
    beta_s = 0.01
    max_bs_out = 0.0
    for U_p, w_p in ((aU_iv, aw_iv), (bU_iv, bw_iv)):
        U_box = (s_dn(U_p[0] - r_s), s_up(U_p[1] + r_s))
        Sb, Qb, elb, ehb, _ = build_chart_boxes(np.array([U_box[0]]), np.array([U_box[1]]), np.array([ETA_N]))
        _, _, DPl, DPh, u_o, w_o, _ = return_with_J_init(Sb, Qb, elb, ehb, h_f=0.008)
        assert s_abs(w_o) < ETA_N, f"Stable-cone image w_o={w_o} exceeds ETA_N"
        D1l, D1h = chart_dPhi_iv(U_box, (-ETA_N, ETA_N))
        D2il, D2ih = chart_dPhi_inv_iv(u_o, w_o)
        T1l, T1h = iv_mat2_mul(DPl, DPh, D1l, D1h)
        M_l, M_h = iv_mat2_mul(D2il, D2ih, T1l, T1h)
        # Backward cone invariance: |A dU + B dw| <= beta_s |C dU + D dw| => |dU| <= ((|B| + beta_s |D|)/(|A|_lo - beta_s |C|_hi)) |dw|
        A_lo = min(abs(M_l[0, 0]), abs(M_h[0, 0])) if (M_l[0, 0] > 0 or M_h[0, 0] < 0) else 0.0
        B_hi = max(abs(M_l[0, 1]), abs(M_h[0, 1]))
        C_hi = max(abs(M_l[1, 0]), abs(M_h[1, 0]))
        D_hi = max(abs(M_l[1, 1]), abs(M_h[1, 1]))
        den_s = s_dn(A_lo - s_up(beta_s * C_hi))
        assert den_s > 1.2, f"Stable cone backward expansion too weak: A_lo={A_lo}, C_hi={C_hi}"
        bs_out = s_up(s_up(B_hi + s_up(beta_s * D_hi)) / den_s)
        assert bs_out < beta_s, f"Backward stable cone failed: bs_out={bs_out} >= beta_s={beta_s}"
        max_bs_out = max(max_bs_out, bs_out)
        # Verify graph stays strictly inside R_a / R_b for all |w| <= ETA_N
        assert s_up(s_up(U_p[1] - U_p[0]) + s_up(beta_s * s_up(ETA_N + s_abs(w_p)))) < r_s

    delta_bnd = s_up(max(aU_iv[1] - aU_iv[0], bU_iv[1] - bU_iv[0]) + s_up(beta_s * s_up(ETA_N + max(s_abs(aw_iv), s_abs(bw_iv)))))
    print(f"[Stage 1] Period-2 orbit + stable cone certified in {time.time()-t0:.2f}s: contr={contr_max:.2e}, rad={kraw_rad:.2e}, bs_out={max_bs_out:.4f}<{beta_s}, delta_bnd={delta_bnd:.2e}", file=sys.stderr)
    return aU_iv, bU_iv, delta_bnd, beta_s


# ==============================================================================
# STAGE 2: Origin Cube B_y Normal Form + Entry + Exit
# ==============================================================================
def certify_stage2():
    t0 = time.time()
    r1, r2, r3 = 0.12, 0.005, 1.0
    s1201 = s_sqrt((1201.0, 1201.0))
    lam1 = s_mul(iv_rat(1, 2), s_add((-11.0, -11.0), s1201))
    lam2 = s_mul(iv_rat(1, 2), s_sub((-11.0, -11.0), s1201))
    lam3 = iv_rat(-8, 3)
    mu1 = s_mul(iv_rat(1, 10), s_add(lam1, (10.0, 10.0)))
    mu2 = s_mul(iv_rat(1, 10), s_add(lam2, (10.0, 10.0)))
    dmu = s_sub(mu1, mu2)
    c1 = s_div((10.0, 10.0), s1201)

    a11 = s_div(c1, lam3); a12 = s_div(c1, s_sub(s_add(lam2, lam3), lam1))
    a21 = s_div(s_neg(c1), s_sub(s_add(lam1, lam3), lam2)); a22 = s_div(s_neg(c1), lam3)
    b11 = s_div(s_neg(mu1), s_sub(s_mul((2.0, 2.0), lam1), lam3))
    b12 = s_div(s_neg(s_add(mu1, mu2)), s_sub(s_add(lam1, lam2), lam3))
    b22 = s_div(s_neg(mu2), s_sub(s_mul((2.0, 2.0), lam2), lam3))

    J_err = np.array([
        [s_up(s_abs(a11) * r3), s_up(s_abs(a12) * r3), s_up(s_abs(a11) * r1 + s_abs(a12) * r2)],
        [s_up(s_abs(a21) * r3), s_up(s_abs(a22) * r3), s_up(s_abs(a21) * r1 + s_abs(a22) * r2)],
        [s_up(2 * s_abs(b11) * r1 + s_abs(b12) * r2), s_up(s_abs(b12) * r1 + 2 * s_abs(b22) * r2), 0.0],
    ])
    J_norm_err = s_up(np.max(np.sum(J_err, axis=1)) * (1.0 + 1e-12))
    assert J_norm_err < 0.2
    rem_inv = s_up(s_up(J_norm_err * J_norm_err) / s_dn(1.0 - J_norm_err))
    Jinv_abs = np.eye(3) + J_err + rem_inv

    y1_iv = (-r1, r1); y2_iv = (-r2, r2); y3_iv = (-r3, r3)
    y12 = s_add(y1_iv, y2_iv); m_lin = s_add(s_mul(mu1, y1_iv), s_mul(mu2, y2_iv))
    Q3_val = s_mul(y12, m_lin); dQ3_1 = s_add(m_lin, s_mul(mu1, y12)); dQ3_2 = s_add(m_lin, s_mul(mu2, y12))
    y3_sq = (0.0, s_up(r3 * r3))

    def bound_R12(ai1, ai2):
        dac = s_mul(s_sub(ai2, ai1), c1)
        lin_a = s_add(s_mul(ai1, y1_iv), s_mul(ai2, y2_iv))
        return [
            s_abs(s_add(s_mul(dac, y3_sq), s_add(s_mul(ai1, Q3_val), s_mul(lin_a, dQ3_1)))),
            s_abs(s_add(s_mul(dac, y3_sq), s_add(s_mul(ai2, Q3_val), s_mul(lin_a, dQ3_2)))),
            s_abs(s_mul((2.0, 2.0), s_mul(dac, s_mul(y12, y3_iv)))),
        ]

    dR_y = np.zeros((3, 3))
    dR_y[0] = bound_R12(a11, a12); dR_y[1] = bound_R12(a21, a22)
    c31 = s_mul(c1, s_add(s_mul((-2.0, -2.0), b11), b12))
    c32 = s_mul(c1, s_add(s_neg(b12), s_mul((2.0, 2.0), b22)))
    L3 = s_add(s_mul(c31, y1_iv), s_mul(c32, y2_iv))
    dR_y[2] = [s_abs(s_mul(s_add(L3, s_mul(c31, y12)), y3_iv)), s_abs(s_mul(s_add(L3, s_mul(c32, y12)), y3_iv)), s_abs(s_mul(y12, L3))]

    dR_ty = np.zeros((3, 3))
    for i in range(3):
        for j in range(3):
            s = 0.0
            for k in range(3): s = s_up(s + s_up(dR_y[i, k] * Jinv_abs[k, j]))
            dR_ty[i, j] = s

    ks = 0.01; ku2 = 0.01; ku3 = 0.01; k23 = 0.01
    assert s_dn(s_dn(lam1[0] - dR_ty[0, 0]) * ks - max(dR_ty[0, 1], dR_ty[0, 2])) > s_up(ks * s_up(max(s_up(lam2[1] + dR_ty[1, 1] + dR_ty[2, 1]), s_up(lam3[1] + dR_ty[2, 2] + dR_ty[1, 2])) + s_up(ks * s_up(dR_ty[1, 0] + dR_ty[2, 0]))))
    lam1_min_u = s_dn(lam1[0] - dR_ty[0, 0] - s_up(ku2 * dR_ty[0, 1]) - s_up(ku3 * dR_ty[0, 2]))
    assert s_dn(lam1_min_u * ku2) > s_up(s_up((lam2[1] + dR_ty[1, 1]) * ku2) + dR_ty[1, 0] + s_up(ku3 * dR_ty[1, 2]))
    assert s_dn(lam1_min_u * ku3) > s_up(s_up((lam3[1] + dR_ty[2, 2]) * ku3) + dR_ty[2, 0] + s_up(ku2 * dR_ty[2, 1]))

    eps_lam1 = s_up(dR_ty[0, 0] + s_up(ks * s_up(dR_ty[1, 0] + dR_ty[2, 0])))
    lam1_eff = (s_dn(lam1[0] - eps_lam1), s_up(lam1[1] + eps_lam1))
    g22 = s_up(dR_ty[1, 1] + s_up(ku2 * dR_ty[0, 1])); g23 = s_up(dR_ty[1, 2] + s_up(ku2 * dR_ty[0, 2]))
    g32 = s_up(dR_ty[2, 1] + s_up(ku3 * dR_ty[0, 1])); g33 = s_up(dR_ty[2, 2] + s_up(ku3 * dR_ty[0, 2]))
    assert s_dn(s_dn(lam3[0] - g33 - s_up(k23 * g32)) * k23) > s_up(s_up(s_up(lam2[1] + g22) * k23) + g23)
    eps_lam3 = s_up(g33 + s_up(k23 * g32))
    lam3_eff = (s_dn(lam3[0] - eps_lam3), s_up(lam3[1] + eps_lam3))
    alpha_iv = (s_dn(-lam3_eff[1] / lam1_eff[1]), s_up(-lam3_eff[0] / lam1_eff[0]))

    # 2B. Entry Flow: S_box -> {z = 1.0} using 8 sub-boxes + exact centered 2D-in-z projection!
    n_in = 8
    u_in_edges = np.linspace(U_G_HAT - DELTA_BOX, U_G_HAT + DELTA_BOX, n_in + 1)
    S_in, Q_in, el_in, eh_in, aux_in = build_chart_boxes(u_in_edges[:-1], u_in_edges[1:], np.full(n_in, ETA_N))
    v1_in, Q1_in, e1l_in, e1h_in, v2_in, e2l_in, e2h_in = init_v1_v2_chart(n_in, Q_in, aux_in, np.full(n_in, ALPHA_N), np.full(n_in, K2_N))
    K1_in = np.zeros((n_in, 3, 3)); K2_in = np.zeros((n_in, 3, 3))
    done_in = np.zeros(n_in, dtype=bool)
    S_p = S_in.copy(); Q_p = Q_in.copy(); el_p = el_in.copy(); eh_p = eh_in.copy()
    v1_p = v1_in.copy(); K1_p = K1_in.copy(); Q1_p = Q1_in.copy(); e1l_p = e1l_in.copy(); e1h_p = e1h_in.copy()
    v2_p = v2_in.copy(); K2_p = K2_in.copy(); e2l_p = e2l_in.copy(); e2h_p = e2h_in.copy()
    tp_in = np.zeros(n_in); dt_span_in = np.zeros(n_in)
    h_f_in = 0.005; t = 0.0
    for _ in range(300):
        act = np.where(~done_in)[0]
        if len(act) == 0: break
        ok_a = S_in[act, 2] >= 1.0
        if np.any(ok_a):
            ai = act[ok_a]
            S_p[ai] = S_in[ai]; Q_p[ai] = Q_in[ai]; el_p[ai] = el_in[ai]; eh_p[ai] = eh_in[ai]
            v1_p[ai] = v1_in[ai]; K1_p[ai] = K1_in[ai]; Q1_p[ai] = Q1_in[ai]; e1l_p[ai] = e1l_in[ai]; e1h_p[ai] = e1h_in[ai]
            v2_p[ai] = v2_in[ai]; K2_p[ai] = K2_in[ai]; e2l_p[ai] = e2l_in[ai]; e2h_p[ai] = e2h_in[ai]
            tp_in[ai] = t
        res = step_batch_v2(
            S_in[act], Q_in[act], el_in[act], eh_in[act],
            v1_in[act], K1_in[act], Q1_in[act], e1l_in[act], e1h_in[act],
            v2_in[act], K2_in[act], e2l_in[act], e2h_in[act], h_f_in,
        )
        hit = res[0][:, 2] < 1.0
        if np.any(hit):
            hi_g = act[hit]; done_in[hi_g] = True; dt_span_in[hi_g] = t + h_f_in - tp_in[hi_g]
        keep = ~hit
        if np.any(keep):
            ak = act[keep]
            S_in[ak], Q_in[ak], el_in[ak], eh_in[ak], v1_in[ak], K1_in[ak], Q1_in[ak], e1l_in[ak], e1h_in[ak], v2_in[ak], K2_in[ak], e2l_in[ak], e2h_in[ak] = [r[keep] for r in res]
        t += h_f_in
    assert np.all(done_in)

    sc, qc, elc, ehc = S_p, Q_p, el_p, eh_p
    v1c, k1c, q1c, e1lc, e1hc = v1_p, K1_p, Q1_p, e1l_p, e1h_p
    v2c, k2c, e2lc, e2hc = v2_p, K2_p, e2l_p, e2h_p
    ts_in = np.zeros(n_in); dt_try = 0.5 * dt_span_in
    for _ in range(12):
        r1s = step_batch_v2(sc, qc, elc, ehc, v1c, k1c, q1c, e1lc, e1hc, v2c, k2c, e2lc, e2hc, dt_try)
        ok = r1s[0][:, 2] >= 1.0
        if np.any(ok):
            sc[ok], qc[ok], elc[ok], ehc[ok], v1c[ok], k1c[ok], q1c[ok], e1lc[ok], e1hc[ok], v2c[ok], k2c[ok], e2lc[ok], e2hc[ok] = [r[ok] for r in r1s]
            ts_in[ok] += dt_try[ok]
        dt_try *= 0.5

    Ee_l = np.zeros((1, 3, 3)); Ee_h = np.zeros((1, 3, 3))
    Ee_l[0, 0, 0], Ee_h[0, 0, 0] = s_div(s_neg(mu2), dmu); Ee_l[0, 0, 1], Ee_h[0, 0, 1] = s_div((1.0, 1.0), dmu)
    Ee_l[0, 1, 0], Ee_h[0, 1, 0] = s_div(mu1, dmu); Ee_l[0, 1, 1], Ee_h[0, 1, 1] = s_div((-1.0, -1.0), dmu)
    y1_in_lo = INF; y1_in_hi = NINF; y2_in_abs = 0.0
    t_in_lo = INF; t_in_hi = NINF
    dy1_lo = INF; dy1_hi = NINF; dy2_dy1_abs = 0.0; d2y2_dy1_abs = 0.0; dist_in_hi = 0.0

    for k in range(n_in):
        s_1 = sc[k:k+1]; q_1 = qc[k:k+1]; el_1 = elc[k:k+1]; eh_1 = ehc[k:k+1]
        v1_1 = v1c[k:k+1]; k1_1 = k1c[k:k+1]; q1_1 = q1c[k:k+1]; e1l_1 = e1lc[k:k+1]; e1h_1 = e1hc[k:k+1]
        v2_1 = v2c[k:k+1]; k2_1 = k2c[k:k+1]; e2l_1 = e2lc[k:k+1]; e2h_1 = e2hc[k:k+1]
        ql, qh = iv_mat3_vec(q_1, q_1, el_1, eh_1)
        ylo = dn(s_1 + ql); yhi = up(s_1 + qh)
        z_lo_k = min(ylo[0, 2], 1.0); z_hi_k = max(yhi[0, 2], 1.0)
        dz_max = s_up(max(abs(yhi[0, 2] - 1.0), abs(1.0 - ylo[0, 2])) + 1e-12)
        # 2D-in-z Picard box around {z = 1.0}
        rad_xy = np.array([1e-3, 1e-3])
        for _ in range(10):
            Bx_iv = (s_dn(ylo[0, 0] - rad_xy[0]), s_up(yhi[0, 0] + rad_xy[0]))
            By_iv = (s_dn(ylo[0, 1] - rad_xy[1]), s_up(yhi[0, 1] + rad_xy[1]))
            Bz_iv = (z_lo_k, z_hi_k)
            fx_iv, fy_iv, fz_iv = lorenz_rhs(Bx_iv, By_iv, Bz_iv)
            assert fz_iv[1] < -1.0, f"fz at z=1 not strictly negative: {fz_iv}"
            G1 = s_div(fx_iv, fz_iv); G2 = s_div(fy_iv, fz_iv)
            rl_x = s_dn(ylo[0, 0] - s_up(dz_max * s_abs(G1))); rh_x = s_up(yhi[0, 0] + s_up(dz_max * s_abs(G1)))
            rl_y = s_dn(ylo[0, 1] - s_up(dz_max * s_abs(G2))); rh_y = s_up(yhi[0, 1] + s_up(dz_max * s_abs(G2)))
            if rl_x >= Bx_iv[0] and rh_x <= Bx_iv[1] and rl_y >= By_iv[0] and rh_y <= By_iv[1]:
                Bx_iv = (rl_x, rh_x); By_iv = (rl_y, rh_y)
                fx_iv, fy_iv, fz_iv = lorenz_rhs(Bx_iv, By_iv, Bz_iv)
                G1 = s_div(fx_iv, fz_iv); G2 = s_div(fy_iv, fz_iv)
                break
            rad_xy = up(rad_xy * 2.5)
        else:
            assert False, "Entry 2D-in-z Picard failed"
        dt_lo_k = s_dn((ylo[0, 2] - 1.0) / (-fz_iv[0])) if ylo[0, 2] >= 1.0 else s_dn((ylo[0, 2] - 1.0) / (-fz_iv[1]))
        dt_hi_k = s_up((yhi[0, 2] - 1.0) / (-fz_iv[1])) if yhi[0, 2] >= 1.0 else s_up((yhi[0, 2] - 1.0) / (-fz_iv[0]))
        t_in_lo = min(t_in_lo, s_dn(tp_in[k] + ts_in[k] + dt_lo_k))
        t_in_hi = max(t_in_hi, s_up(tp_in[k] + ts_in[k] + dt_hi_k))

        # Position on {z = 1.0} via linear + O(dz^2) projection
        Wp_l = np.eye(3)[None, :, :]; Wp_h = np.eye(3)[None, :, :]
        Wp_l[0, 0, 2] = -G1[1]; Wp_h[0, 0, 2] = -G1[0]
        Wp_l[0, 1, 2] = -G2[1]; Wp_h[0, 1, 2] = -G2[0]
        Wp_l[0, 2, 2] = 0.0; Wp_h[0, 2, 2] = 0.0
        EW_l, EW_h = iv_mat3_mul(Ee_l, Ee_h, Wp_l, Wp_h)
        sb_v = np.array([[s_1[0, 0], s_1[0, 1], s_1[0, 2] - 1.0]])
        y0l, y0h = iv_mat3_vec(EW_l, EW_h, sb_v, sb_v)
        EWq_l, EWq_h = iv_mat3_mul(EW_l, EW_h, q_1, q_1)
        yel, yeh = iv_mat3_vec(EWq_l, EWq_h, el_1, eh_1)
        y1_k = (dn(y0l[0, 0] + yel[0, 0]), up(y0h[0, 0] + yeh[0, 0]))
        y2_k = (dn(y0l[0, 1] + yel[0, 1]), up(y0h[0, 1] + yeh[0, 1]))
        y1_in_lo = min(y1_in_lo, y1_k[0]); y1_in_hi = max(y1_in_hi, y1_k[1])
        y2_in_abs = max(y2_in_abs, s_abs(y2_k))

        # Exact 2D-in-z 1st & 2nd variation projection onto {z = 1.0}
        fy0_x, fy0_y, fy0_z = lorenz_rhs((ylo[0, 0], yhi[0, 0]), (ylo[0, 1], yhi[0, 1]), (ylo[0, 2], yhi[0, 2]))
        G1Y = s_div(fy0_x, fy0_z); G2Y = s_div(fy0_y, fy0_z)
        WpY_l = np.eye(3)[None, :, :]; WpY_h = np.eye(3)[None, :, :]
        WpY_l[0, 0, 2] = -G1Y[1]; WpY_h[0, 0, 2] = -G1Y[0]
        WpY_l[0, 1, 2] = -G2Y[1]; WpY_h[0, 1, 2] = -G2Y[0]
        WpY_l[0, 2, 2] = 0.0; WpY_h[0, 2, 2] = 0.0

        DG_l = np.zeros((1, 3, 3)); DG_h = np.zeros((1, 3, 3))
        DG_l[0, 0, 0], DG_h[0, 0, 0] = s_div(s_sub((-10.0, -10.0), s_mul(By_iv, G1)), fz_iv)
        DG_l[0, 0, 1], DG_h[0, 0, 1] = s_div(s_sub((10.0, 10.0), s_mul(Bx_iv, G1)), fz_iv)
        DG_l[0, 1, 0], DG_h[0, 1, 0] = s_div(s_sub(s_sub((28.0, 28.0), Bz_iv), s_mul(By_iv, G2)), fz_iv)
        DG_l[0, 1, 1], DG_h[0, 1, 1] = s_div(s_sub((-1.0, -1.0), s_mul(Bx_iv, G2)), fz_iv)
        Mg = s_up(float(np.max(np.sum(np.maximum(np.abs(DG_l[0]), np.abs(DG_h[0])), axis=1))) * (1.0 + 1e-13))
        dzMg = s_up(dz_max * Mg)
        assert dzMg < 0.25

        fS_x, fS_y, fS_z = lorenz_rhs((s_1[0, 0], s_1[0, 0]), (s_1[0, 1], s_1[0, 1]), (s_1[0, 2], s_1[0, 2]))
        a0 = 0.5 * (v1_1[0, 2] / fS_z[0] + v1_1[0, 2] / fS_z[1])
        fS_l = np.array([[fS_x[0], fS_y[0], fS_z[0]]]); fS_h = np.array([[fS_x[1], fS_y[1], fS_z[1]]])
        v1t_l = dn(v1_1 - up(a0 * fS_h)) if a0 >= 0 else dn(v1_1 - up(a0 * fS_l))
        v1t_h = up(v1_1 - dn(a0 * fS_l)) if a0 >= 0 else up(v1_1 - dn(a0 * fS_h))
        I3_1 = np.eye(3)[None, :, :]
        bx1, by1, bz1 = lorenz_taylor_vec((ylo[0:1, 0], yhi[0:1, 0]), (ylo[0:1, 1], yhi[0:1, 1]), (ylo[0:1, 2], yhi[0:1, 2]), 1)
        vb1 = lorenz_var_taylor_vec(bx1, by1, bz1, I3_1, I3_1, 1)
        Df_l = np.stack([vl[1][0] for vl in vb1], axis=1); Df_h = np.stack([vl[1][1] for vl in vb1], axis=1)
        DfQ_l, DfQ_h = iv_mat3_mul(Df_l, Df_h, q_1, q_1)
        K1r_l = dn(k1_1 - up(a0 * DfQ_h)) if a0 >= 0 else dn(k1_1 - up(a0 * DfQ_l))
        K1r_h = up(k1_1 - dn(a0 * DfQ_l)) if a0 >= 0 else up(k1_1 - dn(a0 * DfQ_h))

        g0l, g0h = iv_mat3_vec(WpY_l, WpY_h, v1t_l, v1t_h)
        Wk1l, Wk1h = iv_mat3_mul(WpY_l, WpY_h, K1r_l, K1r_h)
        gkl, gkh = iv_mat3_vec(Wk1l, Wk1h, el_1, eh_1)
        Wq1l, Wq1h = iv_mat3_mul(WpY_l, WpY_h, q1_1, q1_1)
        gel, geh = iv_mat3_vec(Wq1l, Wq1h, e1l_1, e1h_1)
        g0_l = dn(g0l + dn(gkl + gel)); g0_h = up(g0h + up(gkh + geh))
        g_rad = s_up(s_up(dzMg / s_dn(1.0 - dzMg)) * float(np.max(np.maximum(np.abs(g0_l), np.abs(g0_h)))))
        gB_l = dn(g0_l - g_rad); gB_h = up(g0_h + g_rad); gB_l[0, 2] = 0.0; gB_h[0, 2] = 0.0
        DGg_l, DGg_h = iv_mat3_vec(DG_l, DG_h, gB_l, gB_h)
        dg_rad = up(dz_max * np.maximum(np.abs(DGg_l), np.abs(DGg_h)))
        g_fin_l = dn(g0_l - dg_rad); g_fin_h = up(g0_h + dg_rad)
        eg1_l, eg1_h = iv_mat3_vec(Ee_l, Ee_h, g_fin_l, g_fin_h)
        dy1_k = (eg1_l[0, 0], eg1_h[0, 0]); dy2_k = (eg1_l[0, 1], eg1_h[0, 1])
        assert dy1_k[0] > 10000.0
        dy1_lo = min(dy1_lo, dy1_k[0]); dy1_hi = max(dy1_hi, dy1_k[1])
        dy2_dy1_abs = max(dy2_dy1_abs, s_abs(s_div(dy2_k, dy1_k)))

        # 2nd variation on {z = 1.0} with exact flow cancellation
        f1_iv = (fy0_x, fy0_y, fy0_z)
        k1el, k1eh = iv_mat3_vec(k1_1, k1_1, el_1, eh_1)
        q1el, q1eh = iv_mat3_vec(q1_1, q1_1, e1l_1, e1h_1)
        v1Y_l = dn(v1_1 + dn(k1el + q1el)); v1Y_h = up(v1_1 + up(k1eh + q1eh))
        v1z_iv = (v1Y_l[0, 2], v1Y_h[0, 2])
        dtau1 = s_neg(s_div(v1z_iv, fy0_z))
        Df_v1_l, Df_v1_h = iv_mat3_vec(Df_l, Df_h, v1Y_l, v1Y_h)
        Df_f_l, Df_f_h = iv_mat3_vec(Df_l, Df_h, np.array([[fy0_x[0], fy0_y[0], fy0_z[0]]]), np.array([[fy0_x[1], fy0_y[1], fy0_z[1]]]))
        adj_l = np.zeros((1, 3)); adj_h = np.zeros((1, 3))
        dtau1_sq = s_mul(dtau1, dtau1)
        for ci in range(3):
            t_iv = s_add(s_mul((2.0, 2.0), s_mul(dtau1, (Df_v1_l[0, ci], Df_v1_h[0, ci]))), s_mul(dtau1_sq, (Df_f_l[0, ci], Df_f_h[0, ci])))
            adj_l[0, ci], adj_h[0, ci] = t_iv
        v2_eff_l = dn(v2_1 + adj_l); v2_eff_h = up(v2_1 + adj_h)
        b0 = 0.5 * ((v2_eff_l[0, 2] + v2_eff_h[0, 2]) / (fS_z[0] + fS_z[1]))
        v2t_l = dn(v2_eff_l - up(b0 * fS_h)) if b0 >= 0 else dn(v2_eff_l - up(b0 * fS_l))
        v2t_h = up(v2_eff_h - dn(b0 * fS_l)) if b0 >= 0 else up(v2_eff_h - dn(b0 * fS_h))
        K2r_l = dn(k2_1 - up(b0 * DfQ_h)) if b0 >= 0 else dn(k2_1 - up(b0 * DfQ_l))
        K2r_h = up(k2_1 - dn(b0 * DfQ_l)) if b0 >= 0 else up(k2_1 - dn(b0 * DfQ_h))
        h20l, h20h = iv_mat3_vec(WpY_l, WpY_h, v2t_l, v2t_h)
        Wk2l, Wk2h = iv_mat3_mul(WpY_l, WpY_h, K2r_l, K2r_h)
        h2kl, h2kh = iv_mat3_vec(Wk2l, Wk2h, el_1, eh_1)
        h2el, h2eh = iv_mat3_vec(Wq1l, Wq1h, e2l_1, e2h_1)
        h20_l = dn(h20l + dn(h2kl + h2el)); h20_h = up(h20h + up(h2kh + h2eh))

        gx_iv = (gB_l[0, 0], gB_h[0, 0]); gy_iv = (gB_l[0, 1], gB_h[0, 1])
        bp_iv = s_add(s_mul(By_iv, gx_iv), s_mul(Bx_iv, gy_iv))
        bpp_iv = s_mul((2.0, 2.0), s_mul(gx_iv, gy_iv))
        two_bp = s_mul((2.0, 2.0), bp_iv)
        D2G_l = np.zeros((1, 3)); D2G_h = np.zeros((1, 3))
        for ci, Gi in ((0, G1), (1, G2)):
            num_i = s_add(s_mul(two_bp, (DGg_l[0, ci], DGg_h[0, ci])), s_mul(bpp_iv, Gi))
            D2G_l[0, ci], D2G_h[0, ci] = s_neg(s_div(num_i, fz_iv))
        D2G_max = float(np.max(np.maximum(np.abs(D2G_l), np.abs(D2G_h))))
        h2_max = float(np.max(np.maximum(np.abs(h20_l), np.abs(h20_h))))
        h2r = s_up(s_up(dz_max * s_up(s_up(Mg * h2_max) + D2G_max)) / s_dn(1.0 - dzMg))
        h2B_l = dn(h20_l - h2r); h2B_h = up(h20_h + h2r); h2B_l[0, 2] = 0.0; h2B_h[0, 2] = 0.0
        DGh2_l, DGh2_h = iv_mat3_vec(DG_l, DG_h, h2B_l, h2B_h)
        dh2_rad = up(dz_max * np.maximum(np.abs(dn(DGh2_l + D2G_l)), np.abs(up(DGh2_h + D2G_h))))
        h2_fin_l = dn(h20_l - dh2_rad); h2_fin_h = up(h20_h + dh2_rad)
        eh2_l, eh2_h = iv_mat3_vec(Ee_l, Ee_h, h2_fin_l, h2_fin_h)
        d2y1_k = (eh2_l[0, 0], eh2_h[0, 0]); d2y2_k = (eh2_l[0, 1], eh2_h[0, 1])
        dist_in_hi = max(dist_in_hi, s_up(s_abs(d2y1_k) / s_dn(dy1_k[0] * dy1_k[0])))
        # d^2 y2 / dy1^2 = (d2y2 * dy1 - dy2 * d2y1) / dy1^3
        num_c2 = s_sub(s_mul(d2y2_k, dy1_k), s_mul(dy2_k, d2y1_k))
        d2y2_dy1_abs = max(d2y2_dy1_abs, s_up(s_abs(num_c2) / s_dn(dy1_k[0] * dy1_k[0] * dy1_k[0])))

    y1_in = (y1_in_lo, y1_in_hi)
    y2_in = (-y2_in_abs, y2_in_abs)
    tau_in = (t_in_lo, t_in_hi)
    dy1_dU = (dy1_lo, dy1_hi)
    assert s_abs(y1_in) < 0.095 and y2_in_abs < 0.004

    # 2A+. Certified Positive Invariance of B_y* + 2D Flow-Out Surface y2 = psi(y1, y3) C^2 Cone + Liouville Constants!
    r1_exit = 0.10; r2_star = 0.005; r3_lo_star = -1.0e-4; r3_hi_star = 1.0
    # Positive invariance on |y2| = r2_star, y3 = 1.0, y3 = -1e-4
    assert s_dn((-lam2[1]) * r2_star) > s_up(c1[1] * s_up(s_up(r1_exit + r2_star) * r3_hi_star))
    assert s_up(lam3[1] + s_up(s_up(r1_exit + r2_star) * s_up(s_up(mu1[1] * r1_exit) + s_up(s_abs(mu2) * r2_star)))) < -2.0
    # Minimum of (y1+y2)(mu1*y1+mu2*y2) over y1 in R, |y2|<=r2_star is -((mu1-mu2)^2/(4*mu1))*r2_star^2
    min_q3_lo = s_dn(-s_up(s_up(s_up(dmu[1] * dmu[1]) / s_dn(4.0 * mu1[0])) * s_up(r2_star * r2_star)))
    assert s_dn(s_dn(lam3[1] * r3_lo_star) + min_q3_lo) > 0.0

    # Certify 2D flow-out surface y2 = psi(y1, y3) 1st & 2nd derivative boxes (M1, M3, H11, H13, H33)
    y1_s = (-r1_exit, r1_exit); y2_s = (-r2_star, r2_star); y3_s = (r3_lo_star, r3_hi_star)
    y12_s = s_add(y1_s, y2_s)
    m12_s = s_add(mu1, mu2)
    d1F3_s = s_add(s_mul(s_mul((2.0, 2.0), mu1), y1_s), s_mul(m12_s, y2_s))
    d2F3_s = s_add(s_mul(m12_s, y1_s), s_mul(s_mul((2.0, 2.0), mu2), y2_s))

    # Entry initial values at {y3 = 1.0} (|y1| <= |y1_in|, |y2| <= y2_in_abs)
    y1e = (-s_abs(y1_in), s_abs(y1_in)); y2e = (-y2_in_abs, y2_in_abs); y3e = (1.0, 1.0)
    y12e = s_add(y1e, y2e)
    F1_e = s_add(s_mul(lam1, y1e), s_mul(c1, s_mul(y12e, y3e)))
    F2_e = s_sub(s_mul(lam2, y2e), s_mul(c1, s_mul(y12e, y3e)))
    F3_e = s_add(lam3, s_mul(y12e, s_add(s_mul(mu1, y1e), s_mul(mu2, y2e))))
    assert F3_e[1] < -2.0
    p1_e = (-dy2_dy1_abs, dy2_dy1_abs)
    h11_e = (-d2y2_dy1_abs, d2y2_dy1_abs)
    p3_e = s_div(s_sub(F2_e, s_mul(p1_e, F1_e)), F3_e)
    D1F1_e = s_add(lam1, s_mul(c1, s_add((1.0, 1.0), p1_e)))
    D1F2_e = s_sub(s_mul(lam2, p1_e), s_mul(c1, s_add((1.0, 1.0), p1_e)))
    d1F3_e = s_add(s_mul(s_mul((2.0, 2.0), mu1), y1e), s_mul(m12_s, y2e))
    d2F3_e = s_add(s_mul(m12_s, y1e), s_mul(s_mul((2.0, 2.0), mu2), y2e))
    D1F3_e = s_add(d1F3_e, s_mul(p1_e, d2F3_e))
    h13_e = s_div(s_sub(s_sub(s_sub(D1F2_e, s_mul(p1_e, D1F1_e)), s_mul(p3_e, D1F3_e)), s_mul(h11_e, F1_e)), F3_e)
    D3F1_e = s_mul(c1, s_add(y12e, p3_e))
    D3F2_e = s_sub(s_mul(lam2, p3_e), s_mul(c1, s_add(y12e, p3_e)))
    D3F3_e = s_add(lam3, s_mul(p3_e, d2F3_e))
    h33_e = s_div(s_sub(s_sub(s_sub(D3F2_e, s_mul(p1_e, D3F1_e)), s_mul(p3_e, D3F3_e)), s_mul(h13_e, F1_e)), F3_e)

    M1 = max(0.05, s_up(dy2_dy1_abs * 1.5 + 0.005))
    M3 = max(0.03, s_up(s_abs(p3_e) * 1.5 + 0.005))
    H11 = max(0.20, s_up(d2y2_dy1_abs * 1.5 + 0.02))
    H13 = max(0.20, s_up(s_abs(h13_e) * 1.5 + 0.02))
    H33 = max(0.20, s_up(s_abs(h33_e) * 1.5 + 0.02))
    p1_b = (-M1, M1); p3_b = (-M3, M3)
    op1_b = s_add((1.0, 1.0), p1_b)

    # Check strict inwardness of p1, p3 characteristic ODEs on B_y*
    rhs_p1 = s_sub(s_neg(s_mul(c1, s_mul(s_mul(op1_b, op1_b), y3_s))), s_mul(p3_b, s_add(d1F3_s, s_mul(p1_b, d2F3_s))))
    assert s_dn(s_dn(lam1[0] - lam2[1]) * M1) > s_abs(rhs_p1), f"p1 cone failed: M1={M1}, rhs={rhs_p1}"
    rhs_p3 = s_sub(s_neg(s_mul(c1, s_mul(op1_b, s_add(y12_s, s_mul(p3_b, y3_s))))), s_mul(s_mul(p3_b, p3_b), d2F3_s))
    assert s_dn(s_dn(lam3[0] - lam2[1]) * M3) > s_abs(rhs_p3), f"p3 cone failed: M3={M3}, rhs={rhs_p3}"

    # Check strict inwardness of h11, h13, h33 characteristic ODEs on B_y*
    D1F1_s = s_add(lam1, s_mul(c1, s_mul(op1_b, y3_s)))
    D3F1_s = s_mul(c1, s_add(y12_s, s_mul(p3_b, y3_s)))
    D1F3_s = s_add(d1F3_s, s_mul(p1_b, d2F3_s))
    D3F3_s = s_add(lam3, s_mul(p3_b, d2F3_s))
    d2_comb = s_sub(s_sub(lam2, s_mul(c1, s_mul(op1_b, y3_s))), s_mul(p3_b, d2F3_s))

    # h11 damping: (d2_comb - 2*D1F1_s) < 0
    damp_11 = s_sub(d2_comb, s_mul((2.0, 2.0), D1F1_s))
    assert damp_11[1] < -20.0
    forc_11 = s_add(
        s_mul((2.0, 2.0), s_mul((-H13, H13), D1F3_s)),
        s_mul((2.0, 2.0), s_mul(p3_b, s_mul(op1_b, s_add(mu1, s_mul(mu2, p1_b))))),
    )
    assert s_dn((-damp_11[1]) * H11) > s_abs(forc_11), f"h11 cone failed: H11={H11}"

    # h13 damping: (d2_comb - D1F1_s - D3F3_s) < 0
    damp_13 = s_sub(s_sub(d2_comb, D1F1_s), D3F3_s)
    assert damp_13[1] < -15.0
    forc_13 = s_add(
        s_add(s_mul((-H11, H11), D3F1_s), s_mul((-H33, H33), D1F3_s)),
        s_add(s_mul(c1, s_mul(op1_b, op1_b)), s_mul(s_mul(p3_b, p3_b), s_add(m12_s, s_mul(s_mul((2.0, 2.0), mu2), p1_b)))),
    )
    assert s_dn((-damp_13[1]) * H13) > s_abs(forc_13), f"h13 cone failed: H13={H13}"

    # h33 damping: (d2_comb - 2*D3F3_s) < 0
    damp_33 = s_sub(d2_comb, s_mul((2.0, 2.0), D3F3_s))
    assert damp_33[1] < -10.0
    forc_33 = s_add(
        s_mul((2.0, 2.0), s_mul((-H13, H13), D3F1_s)),
        s_add(s_mul((2.0, 2.0), s_mul(c1, s_mul(op1_b, p3_b))), s_mul((2.0, 2.0), s_mul(mu2, s_mul(p3_b, s_mul(p3_b, p3_b))))),
    )
    assert s_dn((-damp_33[1]) * H33) > s_abs(forc_33), f"h33 cone failed: H33={H33}"

    # 2D reduced ODE G(y1, y3) = (F1, F3)|_{y2=psi(y1,y3)}: 1st-variation cone |v3| <= Kv |v1| + Liouville bounds!
    A13 = s_abs(D3F1_s); A31 = s_abs(D1F3_s)
    Kv = 0.08
    assert s_dn(s_dn(D1F1_s[0] - D3F3_s[1]) * Kv) > s_up(A31 + s_up(A13 * s_up(Kv * Kv))), "2D v3/v1 cone failed"
    nu1_hi = s_up(D1F1_s[1] + s_up(A13 * Kv))
    divG_iv = s_add(D1F1_s, D3F3_s)
    d_lo, d_hi = divG_iv
    assert d_lo > 5.0
    # grad(div G) bounds on B_y*
    D1_divG = s_abs(s_add(s_add(s_mul(c1, s_mul((-H11, H11), y3_s)), s_mul((-H13, H13), d2F3_s)), s_mul(p3_b, s_add(m12_s, s_mul(s_mul((2.0, 2.0), mu2), p1_b)))))
    D3_divG = s_abs(s_add(s_add(s_mul(c1, op1_b), s_mul(c1, s_mul((-H13, H13), y3_s))), s_add(s_mul((-H33, H33), d2F3_s), s_mul((2.0, 2.0), s_mul(mu2, s_mul(p3_b, p3_b))))))

    # Exit flux |G1(r1_exit, y3)| on y1 = r1_exit, |y2| <= r2_star, y3 in y3_s
    G1_ex_iv = s_add(s_mul(lam1, (r1_exit, r1_exit)), s_mul(c1, s_mul(s_add((r1_exit, r1_exit), y2_s), y3_s)))
    assert G1_ex_iv[0] > 0.8
    G3_in_abs_lo = -F3_e[1]; G3_in_abs_hi = -F3_e[0]
    c_g_lo = s_dn(G3_in_abs_lo / G1_ex_iv[1])
    c_g_hi = s_up(G3_in_abs_hi / G1_ex_iv[0])
    # Liouville distortion bound: D(g)(y1_in) <= C0_cube + C1_cube * exp((nu1_hi - d_lo)*T)
    C0_cube = s_up(s_up(s_up(A31 / G3_in_abs_lo) / c_g_lo) + s_up(A13 / G1_ex_iv[0]))
    C1_cube = s_up(s_up(s_abs(divG_iv) / G3_in_abs_lo) + s_up(s_up(D1_divG + s_up(Kv * D3_divG)) / s_dn(c_g_lo * nu1_hi)))
    gamma_exp = s_up(s_up(nu1_hi - d_lo) / lam1_eff[0])
    assert gamma_exp < 0.85, f"Liouville exponent gamma_exp={gamma_exp} too large"

    # Bounds linking original y1 to normal-form straightened coordinate hat_y1 = tilde_y1 - phi_s(tilde_y2, tilde_y3)
    # At exit (y1 = r1_exit, |y2| <= r2_star, y3 in [-1e-4, 1.0]): |hat_y1| <= r1_tilde_hi
    ty1_ex_hi = s_up(r1_exit + s_up(s_up(s_abs(a11) * r1_exit + s_abs(a12) * r2_star) * r3_hi_star))
    ty2_ex_hi = s_up(r2_star + s_up(s_up(s_abs(a21) * r1_exit + s_abs(a22) * r2_star) * r3_hi_star))
    ty3_ex_hi = s_up(r3_hi_star + s_up(s_abs(b11) * r1_exit * r1_exit + s_abs(b12) * r1_exit * r2_star + s_abs(b22) * r2_star * r2_star))
    r1_tilde_hi = s_up(ty1_ex_hi + s_up(ks * s_up(ty2_ex_hi + ty3_ex_hi)))
    # Lower bound on |d(hat_y1)/dU| at entry {y3 = 1.0} using d(tilde_y)/dy = I + DQ(y)
    # |d(hat_y1)/dy1| >= (1 - |a11|*1) - ks*(|a21|*1 + 2|b11|r1 + |b12|r2) - (|a12|*1 + ks*(1 + |a22| + ...)) * M1
    dq11_e = s_abs(a11); dq12_e = s_abs(a12)
    dq21_e = s_abs(a21); dq22_e = s_abs(a22)
    dq31_e = s_up(2.0 * s_abs(b11) * s_abs(y1_in) + s_abs(b12) * y2_in_abs)
    dq32_e = s_up(s_abs(b12) * s_abs(y1_in) + 2.0 * s_abs(b22) * y2_in_abs)
    dhy1_dy1_lo = s_dn(
        s_dn(1.0 - dq11_e)
        - s_up(ks * s_up(dq21_e + dq31_e))
        - s_up(dy2_dy1_abs * s_up(dq12_e + s_up(ks * s_up(1.0 + s_up(dq22_e + dq32_e)))))
    )
    assert dhy1_dy1_lo > 0.75
    c_hat_in_lo = s_dn(dhy1_dy1_lo * dy1_dU[0])

    # 2C. Vectorized C^2 Exit Flow: {y1 = 0.10, |y2| <= 0.005, z in [-1e-4, 1.0]} -> first hit on Sigma={z=27}!
    n_ex = 32
    z_edges = np.linspace(r3_lo_star, r3_hi_star, n_ex + 1)
    mu1_mid = 0.5 * (mu1[0] + mu1[1]); mu2_mid = 0.5 * (mu2[0] + mu2[1])
    v_y2 = np.array([1.0, mu2_mid]); v_y2 /= np.linalg.norm(v_y2)
    v_n2 = np.array([-v_y2[1], v_y2[0]])
    Q_ex = np.broadcast_to(np.array([[v_n2[0], v_y2[0], 0.0], [v_n2[1], v_y2[1], 0.0], [0.0, 0.0, 1.0]]), (n_ex, 3, 3)).copy()
    S_ex = np.column_stack([np.full(n_ex, r1_exit), np.full(n_ex, mu1_mid * r1_exit), 0.5 * (z_edges[:-1] + z_edges[1:])])
    r_mu1 = s_up(0.5 * (mu1[1] - mu1[0]) * r1_exit + 1e-12)
    r_mu2 = s_up(0.5 * (mu2[1] - mu2[0]) * r2_star + 1e-12)
    norm_y2 = s_up(math.sqrt(1.0 + mu2_mid * mu2_mid) * r2_star + r_mu1 + r_mu2 + 1e-10)
    r_n2 = s_up(r_mu1 + r_mu2 + 1e-10)
    hz_ex = s_up(0.5 * (z_edges[1] - z_edges[0]) + 1e-12)
    el_ex = np.column_stack([np.full(n_ex, -r_n2), np.full(n_ex, -norm_y2), np.full(n_ex, -hz_ex)])
    eh_ex = -el_ex

    # Exit-face curve tangent & curvature from certified 2D flow-out cone: |dy2/dy3| <= M3, |d2y2/dy3^2| <= H33
    v1_ex = np.column_stack([np.zeros(n_ex), np.zeros(n_ex), np.ones(n_ex)])
    Q1_ex = Q_ex.copy()
    r_v1 = s_up(math.sqrt(1.0 + mu2_mid * mu2_mid) * M3 + 0.5 * (mu2[1] - mu2[0]) * M3 + 1e-10)
    r_v1n = s_up(0.5 * (mu2[1] - mu2[0]) * M3 + 1e-10)
    e1l_ex = np.column_stack([np.full(n_ex, -r_v1n), np.full(n_ex, -r_v1), np.zeros(n_ex)])
    e1h_ex = -e1l_ex
    v2_ex = np.zeros((n_ex, 3))
    r_v2 = s_up(math.sqrt(1.0 + mu2_mid * mu2_mid) * H33 + 0.5 * (mu2[1] - mu2[0]) * H33 + 1e-10)
    r_v2n = s_up(0.5 * (mu2[1] - mu2[0]) * H33 + 1e-10)
    e2l_ex = np.column_stack([np.full(n_ex, -r_v2n), np.full(n_ex, -r_v2), np.zeros(n_ex)])
    e2h_ex = -e2l_ex
    K1_ex = np.zeros((n_ex, 3, 3)); K2_ex = np.zeros((n_ex, 3, 3))

    done_ex = np.zeros(n_ex, dtype=bool); armed_ex = np.zeros(n_ex, dtype=bool)
    Sp_ex = S_ex.copy(); Qp_ex = Q_ex.copy(); elp_ex = el_ex.copy(); ehp_ex = eh_ex.copy()
    v1p_ex = v1_ex.copy(); k1p_ex = K1_ex.copy(); q1p_ex = Q1_ex.copy(); e1lp_ex = e1l_ex.copy(); e1hp_ex = e1h_ex.copy()
    v2p_ex = v2_ex.copy(); k2p_ex = K2_ex.copy(); e2lp_ex = e2l_ex.copy(); e2hp_ex = e2h_ex.copy()
    tp_ex = np.zeros(n_ex); dt_span_ex = np.zeros(n_ex)
    t_ex = 0.0; h_ex = 0.008
    for _ in range(300):
        act = np.where(~done_ex)[0]
        if len(act) == 0: break
        arm_now = S_ex[act, 2] >= 27.0
        if np.any(arm_now):
            ai = act[arm_now]; armed_ex[ai] = True
            Sp_ex[ai] = S_ex[ai]; Qp_ex[ai] = Q_ex[ai]; elp_ex[ai] = el_ex[ai]; ehp_ex[ai] = eh_ex[ai]
            v1p_ex[ai] = v1_ex[ai]; k1p_ex[ai] = K1_ex[ai]; q1p_ex[ai] = Q1_ex[ai]; e1lp_ex[ai] = e1l_ex[ai]; e1hp_ex[ai] = e1h_ex[ai]
            v2p_ex[ai] = v2_ex[ai]; k2p_ex[ai] = K2_ex[ai]; e2lp_ex[ai] = e2l_ex[ai]; e2hp_ex[ai] = e2h_ex[ai]
            tp_ex[ai] = t_ex
        res = step_batch_v2(
            S_ex[act], Q_ex[act], el_ex[act], eh_ex[act],
            v1_ex[act], K1_ex[act], Q1_ex[act], e1l_ex[act], e1h_ex[act],
            v2_ex[act], K2_ex[act], e2l_ex[act], e2h_ex[act], h_ex,
        )
        hit = armed_ex[act] & (res[0][:, 2] < 27.0)
        if np.any(hit):
            hi_g = act[hit]; done_ex[hi_g] = True; dt_span_ex[hi_g] = t_ex + h_ex - tp_ex[hi_g]
        keep = ~hit
        if np.any(keep):
            ak = act[keep]
            S_ex[ak], Q_ex[ak], el_ex[ak], eh_ex[ak], v1_ex[ak], K1_ex[ak], Q1_ex[ak], e1l_ex[ak], e1h_ex[ak], v2_ex[ak], K2_ex[ak], e2l_ex[ak], e2h_ex[ak] = [r[keep] for r in res]
        t_ex += h_ex
    assert np.all(done_ex)

    sc, qc, elc, ehc = Sp_ex, Qp_ex, elp_ex, ehp_ex
    v1c, k1c, q1c, e1lc, e1hc = v1p_ex, k1p_ex, q1p_ex, e1lp_ex, e1hp_ex
    v2c, k2c, e2lc, e2hc = v2p_ex, k2p_ex, e2lp_ex, e2hp_ex
    ts = np.zeros(n_ex); dt_try = 0.5 * dt_span_ex
    for _ in range(10):
        r1s = step_batch_v2(sc, qc, elc, ehc, v1c, k1c, q1c, e1lc, e1hc, v2c, k2c, e2lc, e2hc, dt_try)
        ok = r1s[0][:, 2] >= 27.0
        if np.any(ok):
            sc[ok], qc[ok], elc[ok], ehc[ok], v1c[ok], k1c[ok], q1c[ok], e1lc[ok], e1hc[ok], v2c[ok], k2c[ok], e2lc[ok], e2hc[ok] = [r[ok] for r in r1s]
            ts[ok] += dt_try[ok]
        dt_try *= 0.5
    ex_u_lo = np.zeros(n_ex); ex_u_hi = np.zeros(n_ex); ex_w_abs = np.zeros(n_ex)
    ex_t_lo = np.zeros(n_ex); ex_t_hi = np.zeros(n_ex)
    ex_g1_lo = np.zeros(n_ex); ex_g1_hi = np.zeros(n_ex)
    ex_dist = np.zeros(n_ex); ex_sl = np.zeros(n_ex); ex_cv = np.zeros(n_ex)
    for k in range(n_ex):
        uo, wo, to, g1o, d1, sl1, cv1, _ = project_z27_crossing(
            sc[k:k+1], qc[k:k+1], elc[k:k+1], ehc[k:k+1],
            v1c[k:k+1], k1c[k:k+1], q1c[k:k+1], e1lc[k:k+1], e1hc[k:k+1],
            v2c[k:k+1], k2c[k:k+1], e2lc[k:k+1], e2hc[k:k+1], t_base=tp_ex[k] + ts[k],
        )
        ex_u_lo[k], ex_u_hi[k] = uo; ex_w_abs[k] = s_abs(wo); ex_t_lo[k], ex_t_hi[k] = to
        ex_g1_lo[k], ex_g1_hi[k] = g1o; ex_dist[k] = d1; ex_sl[k] = sl1; ex_cv[k] = cv1
    ex_u_range = (float(np.min(ex_u_lo)), float(np.max(ex_u_hi)))
    ex_max_w = float(np.max(ex_w_abs)); ex_max_sl = float(np.max(ex_sl)); ex_max_cv = float(np.max(ex_cv))
    ex_tau = (float(np.min(ex_t_lo)), float(np.max(ex_t_hi)))
    ex_g1 = (float(np.min(ex_g1_lo)), float(np.max(ex_g1_hi)))
    ex_dist_hi = float(np.max(ex_dist))
    assert ex_u_range[0] >= 9.0 and ex_u_range[1] <= U_MAX_GLOB
    assert ex_max_w < ETA_OUT and ex_max_sl < ALPHA_OUT and ex_max_cv < K2_OUT
    print(f"[Stage 2] Origin cube + 2D C^2 surface + Liouville + exit C^2 certified in {time.time()-t0:.2f}s:", file=sys.stderr)
    print(f"          alpha=[{alpha_iv[0]:.5f},{alpha_iv[1]:.5f}], gamma={gamma_exp:.4f}, y1=[{y1_in[0]:+.4f},{y1_in[1]:+.4f}], dist_in={dist_in_hi:.4f}", file=sys.stderr)
    print(f"          exit: u=[{ex_u_range[0]:.3f},{ex_u_range[1]:.3f}], g1=[{ex_g1[0]:.4f},{ex_g1[1]:.4f}], dist={ex_dist_hi:.3f}, w={ex_max_w:.2e}, sl={ex_max_sl:.4f}, cv={ex_max_cv:.3f}", file=sys.stderr)
    return {
        "lam1_eff": lam1_eff, "lam3_eff": lam3_eff, "alpha": alpha_iv,
        "tau_in": tau_in, "y1_in": y1_in, "dy1_dU": dy1_dU, "c_hat_in_lo": c_hat_in_lo,
        "dist_in_hi": dist_in_hi, "c_g_lo": c_g_lo, "c_g_hi": c_g_hi,
        "d_lo": d_lo, "d_hi": d_hi, "C0_cube": C0_cube, "C1_cube": C1_cube,
        "gamma_exp": gamma_exp, "r1_tilde_hi": r1_tilde_hi,
        "ex_u_range": ex_u_range, "ex_tau": ex_tau, "ex_g1": ex_g1, "ex_dist_hi": ex_dist_hi,
        "r1_exit": r1_exit, "r3": r3,
    }


# ==============================================================================
# STAGE 3: Vectorized 1-Step Global Atlas + Intermediate Section {|x|=1} Collar
# ==============================================================================
def run_1step_atlas_vec(u_edges, eta_arr, alpha_arr=None, k2_arr=None, h_f=0.008):
    """Fully vectorized 1-step return map with coupled 2-jet Lohner & vectorized crossing bisection!"""
    M = len(u_edges) - 1
    S, Q, el, eh, aux = build_chart_boxes(u_edges[:-1].copy(), u_edges[1:].copy(), eta_arr)
    v1_hat, Q1, e1_lo, e1_hi, v2_hat, e2_lo, e2_hi = init_v1_v2_chart(M, Q, aux, alpha_arr=alpha_arr, k2_arr=k2_arr)
    K1 = np.zeros((M, 3, 3))
    K2 = np.zeros((M, 3, 3))

    done = np.zeros(M, dtype=bool)
    seen_below = np.zeros(M, dtype=bool)
    armed = np.zeros(M, dtype=bool)
    S_prev = S.copy(); Q_prev = Q.copy(); el_prev = el.copy(); eh_prev = eh.copy()
    v1_prev = v1_hat.copy(); K1_prev = K1.copy(); Q1_prev = Q1.copy(); e1l_prev = e1_lo.copy(); e1h_prev = e1_hi.copy()
    v2_prev = v2_hat.copy(); K2_prev = K2.copy(); e2l_prev = e2_lo.copy(); e2h_prev = e2_hi.copy()
    t_prev = np.zeros(M); dt_span = np.zeros(M)

    t = 0.0
    for _ in range(350):
        act = np.where(~done)[0]
        if len(act) == 0:
            break
        seen_below[act[(~seen_below[act]) & (S[act, 2] < 26.5)]] = True
        arm_now = seen_below[act] & (S[act, 2] >= 27.0)
        if np.any(arm_now):
            ai = act[arm_now]
            armed[ai] = True
            S_prev[ai] = S[ai]; Q_prev[ai] = Q[ai]; el_prev[ai] = el[ai]; eh_prev[ai] = eh[ai]
            v1_prev[ai] = v1_hat[ai]; K1_prev[ai] = K1[ai]; Q1_prev[ai] = Q1[ai]; e1l_prev[ai] = e1_lo[ai]; e1h_prev[ai] = e1_hi[ai]
            v2_prev[ai] = v2_hat[ai]; K2_prev[ai] = K2[ai]; e2l_prev[ai] = e2_lo[ai]; e2h_prev[ai] = e2_hi[ai]
            t_prev[ai] = t

        res = step_batch_v2(
            S[act], Q[act], el[act], eh[act],
            v1_hat[act], K1[act], Q1[act], e1_lo[act], e1_hi[act],
            v2_hat[act], K2[act], e2_lo[act], e2_hi[act], h_f,
        )
        Sn = res[0]
        hit = armed[act] & (Sn[:, 2] < 27.0)
        if np.any(hit):
            hi_g = act[hit]
            done[hi_g] = True
            dt_span[hi_g] = t + h_f - t_prev[hi_g]
        keep = ~hit
        if np.any(keep):
            ak = act[keep]
            S[ak], Q[ak], el[ak], eh[ak], v1_hat[ak], K1[ak], Q1[ak], e1_lo[ak], e1_hi[ak], v2_hat[ak], K2[ak], e2_lo[ak], e2_hi[ak] = [r[keep] for r in res]
        t += h_f
    assert np.all(done), f"Atlas boxes not returned: {np.sum(~done)}"

    sc, qc, elc, ehc = S_prev, Q_prev, el_prev, eh_prev
    v1c, k1c, q1c, e1lc, e1hc = v1_prev, K1_prev, Q1_prev, e1l_prev, e1h_prev
    v2c, k2c, e2lc, e2hc = v2_prev, K2_prev, e2l_prev, e2h_prev
    ts = np.zeros(M)
    dt_try = 0.5 * dt_span
    for _ in range(10):
        r1 = step_batch_v2(sc, qc, elc, ehc, v1c, k1c, q1c, e1lc, e1hc, v2c, k2c, e2lc, e2hc, dt_try)
        ok = r1[0][:, 2] >= 27.0
        if np.any(ok):
            sc[ok], qc[ok], elc[ok], ehc[ok], v1c[ok], k1c[ok], q1c[ok], e1lc[ok], e1hc[ok], v2c[ok], k2c[ok], e2lc[ok], e2hc[ok] = [r[ok] for r in r1]
            ts[ok] += dt_try[ok]
        dt_try *= 0.5

    out_u_lo = np.zeros(M); out_u_hi = np.zeros(M)
    out_w_lo = np.zeros(M); out_w_hi = np.zeros(M)
    out_g1_lo = np.zeros(M); out_g1_hi = np.zeros(M); out_g1_sgn = np.zeros(M)
    out_dist_hi = np.zeros(M); out_slope_hi = np.zeros(M); out_curv_hi = np.zeros(M)
    out_tau_lo = np.zeros(M); out_tau_hi = np.zeros(M)
    for k in range(M):
        uo, wo, to, g1o, disto, slo, cvo, gsgn = project_z27_crossing(
            sc[k:k+1], qc[k:k+1], elc[k:k+1], ehc[k:k+1],
            v1c[k:k+1], k1c[k:k+1], q1c[k:k+1], e1lc[k:k+1], e1hc[k:k+1],
            v2c[k:k+1], k2c[k:k+1], e2lc[k:k+1], e2hc[k:k+1], t_base=t_prev[k] + ts[k],
        )
        out_u_lo[k], out_u_hi[k] = uo; out_w_lo[k], out_w_hi[k] = wo
        out_tau_lo[k], out_tau_hi[k] = to; out_g1_lo[k], out_g1_hi[k] = g1o; out_g1_sgn[k] = gsgn
        out_dist_hi[k] = disto; out_slope_hi[k] = slo; out_curv_hi[k] = cvo
    return {
        "u_lo": u_edges[:-1], "u_hi": u_edges[1:],
        "out_u_lo": out_u_lo, "out_u_hi": out_u_hi,
        "out_w_lo": out_w_lo, "out_w_hi": out_w_hi,
        "g1_lo": out_g1_lo, "g1_hi": out_g1_hi, "g1_sgn": out_g1_sgn,
        "dist_hi": out_dist_hi, "slope_hi": out_slope_hi, "curv_hi": out_curv_hi,
        "tau_lo": out_tau_lo, "tau_hi": out_tau_hi,
    }


def run_collar_via_x1(left_col_edges, right_col_edges):
    """
    Certify singular collar boxes [U_g - 0.05, U_g - 1.5e-6] (exiting x=-1) and
    [U_g + 1.5e-6, U_g + 0.05] (exiting x=+1) in TWO fast steps:
      Step A: Sigma -> {|x| = 1.0} with exact centered 2D-in-x projection
      Step B: Wing Atlas on {x = -1.0} using certified per-box (eta, alpha, k2) from Step A -> Sigma
    Composes via exact chain rule!
    """
    def integrate_to_x1(u_edges, sgn_x, h_f=0.007):
        M = len(u_edges) - 1
        S, Q, el, eh, aux = build_chart_boxes(u_edges[:-1].copy(), u_edges[1:].copy(), np.full(M, ETA_N))
        v1_hat, Q1, e1_lo, e1_hi, v2_hat, e2_lo, e2_hi = init_v1_v2_chart(M, Q, aux, np.full(M, ALPHA_N), np.full(M, K2_N))
        K1 = np.zeros((M, 3, 3)); K2 = np.zeros((M, 3, 3))
        done = np.zeros(M, dtype=bool); went_in = np.zeros(M, dtype=bool); armed = np.zeros(M, dtype=bool)
        S_prev = S.copy(); Q_prev = Q.copy(); el_prev = el.copy(); eh_prev = eh.copy()
        v1_prev = v1_hat.copy(); K1_prev = K1.copy(); Q1_prev = Q1.copy(); e1l_prev = e1_lo.copy(); e1h_prev = e1_hi.copy()
        v2_prev = v2_hat.copy(); K2_prev = K2.copy(); e2l_prev = e2_lo.copy(); e2h_prev = e2_hi.copy()
        t_prev = np.zeros(M); dt_span = np.zeros(M)
        t = 0.0
        for _ in range(400):
            act = np.where(~done)[0]
            if len(act) == 0: break
            went_in[act[(~went_in[act]) & (np.abs(S[act, 0]) < 0.7)]] = True
            before_wall = (S[act, 0] >= -1.0) if sgn_x < 0 else (S[act, 0] <= 1.0)
            arm_now = went_in[act] & before_wall
            if np.any(arm_now):
                ai = act[arm_now]; armed[ai] = True
                S_prev[ai] = S[ai]; Q_prev[ai] = Q[ai]; el_prev[ai] = el[ai]; eh_prev[ai] = eh[ai]
                v1_prev[ai] = v1_hat[ai]; K1_prev[ai] = K1[ai]; Q1_prev[ai] = Q1[ai]; e1l_prev[ai] = e1_lo[ai]; e1h_prev[ai] = e1_hi[ai]
                v2_prev[ai] = v2_hat[ai]; K2_prev[ai] = K2[ai]; e2l_prev[ai] = e2_lo[ai]; e2h_prev[ai] = e2_hi[ai]
                t_prev[ai] = t
            res = step_batch_v2(
                S[act], Q[act], el[act], eh[act],
                v1_hat[act], K1[act], Q1[act], e1_lo[act], e1_hi[act],
                v2_hat[act], K2[act], e2_lo[act], e2_hi[act], h_f,
            )
            Sn = res[0]
            crossed = (Sn[:, 0] < -1.0) if sgn_x < 0 else (Sn[:, 0] > 1.0)
            hit = armed[act] & crossed
            if np.any(hit):
                hi_g = act[hit]; done[hi_g] = True; dt_span[hi_g] = t + h_f - t_prev[hi_g]
            keep = ~hit
            if np.any(keep):
                ak = act[keep]
                S[ak], Q[ak], el[ak], eh[ak], v1_hat[ak], K1[ak], Q1[ak], e1_lo[ak], e1_hi[ak], v2_hat[ak], K2[ak], e2_lo[ak], e2_hi[ak] = [r[keep] for r in res]
            t += h_f
        assert np.all(done), f"Collar boxes (sgn_x={sgn_x}) did not reach |x|=1: {np.sum(~done)}"

        sc, qc, elc, ehc = S_prev, Q_prev, el_prev, eh_prev
        v1c, k1c, q1c, e1lc, e1hc = v1_prev, K1_prev, Q1_prev, e1l_prev, e1h_prev
        v2c, k2c, e2lc, e2hc = v2_prev, K2_prev, e2l_prev, e2h_prev
        ts = np.zeros(M); dt_try = 0.5 * dt_span
        for _ in range(10):
            r1 = step_batch_v2(sc, qc, elc, ehc, v1c, k1c, q1c, e1lc, e1hc, v2c, k2c, e2lc, e2hc, dt_try)
            ok = (r1[0][:, 0] >= -1.0) if sgn_x < 0 else (r1[0][:, 0] <= 1.0)
            if np.any(ok):
                sc[ok], qc[ok], elc[ok], ehc[ok], v1c[ok], k1c[ok], q1c[ok], e1lc[ok], e1hc[ok], v2c[ok], k2c[ok], e2lc[ok], e2hc[ok] = [r[ok] for r in r1]
                ts[ok] += dt_try[ok]
            dt_try *= 0.5

        z_lo = np.zeros(M); z_hi = np.zeros(M); w_abs = np.zeros(M)
        t_lo = np.zeros(M); t_hi = np.zeros(M); g1_lo = np.zeros(M); g1_hi = np.zeros(M)
        dist_hi = np.zeros(M); sl_hi = np.zeros(M); cv_hi = np.zeros(M)
        for k in range(M):
            zo, wo, to, dz1, d1, sl1, cv1 = project_x1_crossing(
                sc[k:k+1], qc[k:k+1], elc[k:k+1], ehc[k:k+1],
                v1c[k:k+1], k1c[k:k+1], q1c[k:k+1], e1lc[k:k+1], e1hc[k:k+1],
                v2c[k:k+1], k2c[k:k+1], e2lc[k:k+1], e2hc[k:k+1], sgn_x, t_prev[k] + ts[k],
            )
            z_lo[k], z_hi[k] = zo; w_abs[k] = s_abs(wo)
            t_lo[k], t_hi[k] = to; g1_lo[k], g1_hi[k] = dz1
            dist_hi[k] = d1; sl_hi[k] = sl1; cv_hi[k] = cv1
        return z_lo, z_hi, t_lo, t_hi, g1_lo, g1_hi, dist_hi, w_abs, sl_hi, cv_hi

    cL = integrate_to_x1(left_col_edges, sgn_x=-1.0)
    cR = integrate_to_x1(right_col_edges, sgn_x=+1.0)
    z_all_lo = np.concatenate([cL[0], cR[0]])
    z_all_hi = np.concatenate([cL[1], cR[1]])
    w_all = np.concatenate([cL[7], cR[7]])
    sl_all = np.concatenate([cL[8], cR[8]])
    cv_all = np.concatenate([cL[9], cR[9]])
    z_min_all = float(np.min(z_all_lo))
    z_max_all = float(np.max(z_all_hi))

    # Build Wing Atlas on {x = -1.0} with exact per-box certified (eta, alpha, k2) from overlapping collar boxes!
    nz = 180
    z_edges = np.linspace(max(0.05, z_min_all - 0.005), z_max_all + 0.005, nz + 1)
    zc = 0.5 * (z_edges[:-1] + z_edges[1:])
    eta_x1_arr = np.zeros(nz); al_x1_arr = np.zeros(nz); k2_x1_arr = np.zeros(nz)
    for k in range(nz):
        ov = np.where((z_all_lo < z_edges[k + 1]) & (z_all_hi > z_edges[k]))[0]
        if len(ov) > 0:
            eta_x1_arr[k] = s_up(float(np.max(w_all[ov])) * 1.02 + 1e-6)
            al_x1_arr[k] = s_up(float(np.max(sl_all[ov])) * 1.02 + 1e-5)
            k2_x1_arr[k] = s_up(float(np.max(cv_all[ov])) * 1.02 + 1e-4)
        else:
            eta_x1_arr[k] = 1e-4; al_x1_arr[k] = 1e-3; k2_x1_arr[k] = 0.1

    q0 = eval_poly_plain_f(QX1_NUM, QX1_DEN, zc, 0)
    S_w = np.column_stack([np.full(nz, -1.0), q0, zc])
    Q_w = np.broadcast_to(np.eye(3), (nz, 3, 3)).copy()
    z_iv = (z_edges[:-1], z_edges[1:])
    qz_iv = eval_poly_plain(QX1_IV, z_iv)
    dqz_iv = eval_poly_plain(DQX1_IV, z_iv)
    d2qz_iv = eval_poly_plain(D2QX1_IV, z_iv)
    el_w = np.column_stack([np.zeros(nz), dn(qz_iv[0] - q0 - eta_x1_arr), dn(z_edges[:-1] - zc)])
    eh_w = np.column_stack([np.zeros(nz), up(qz_iv[1] - q0 + eta_x1_arr), up(z_edges[1:] - zc)])
    dy1_iv = v_add(dqz_iv, (-al_x1_arr, al_x1_arr))
    dy2_iv = v_add(d2qz_iv, (-k2_x1_arr, k2_x1_arr))
    v1_w = np.column_stack([np.zeros(nz), 0.5 * (dy1_iv[0] + dy1_iv[1]), np.ones(nz)])
    Q1_w = np.broadcast_to(np.eye(3), (nz, 3, 3)).copy()
    e1l_w = np.column_stack([np.zeros(nz), dn(dy1_iv[0] - v1_w[:, 1]), np.zeros(nz)])
    e1h_w = np.column_stack([np.zeros(nz), up(dy1_iv[1] - v1_w[:, 1]), np.zeros(nz)])
    v2_w = np.column_stack([np.zeros(nz), 0.5 * (dy2_iv[0] + dy2_iv[1]), np.zeros(nz)])
    e2l_w = np.column_stack([np.zeros(nz), dn(dy2_iv[0] - v2_w[:, 1]), np.zeros(nz)])
    e2h_w = np.column_stack([np.zeros(nz), up(dy2_iv[1] - v2_w[:, 1]), np.zeros(nz)])
    K1_w = np.zeros((nz, 3, 3)); K2_w = np.zeros((nz, 3, 3))

    done_w = np.zeros(nz, dtype=bool); armed_w = np.zeros(nz, dtype=bool)
    Sp_w = S_w.copy(); Qp_w = Q_w.copy(); elp_w = el_w.copy(); ehp_w = eh_w.copy()
    v1p_w = v1_w.copy(); K1p_w = K1_w.copy(); Q1p_w = Q1_w.copy(); e1lp_w = e1l_w.copy(); e1hp_w = e1h_w.copy()
    v2p_w = v2_w.copy(); K2p_w = K2_w.copy(); e2lp_w = e2l_w.copy(); e2hp_w = e2h_w.copy()
    tp_w = np.zeros(nz); dt_span_w = np.zeros(nz)
    t = 0.0; h_w = 0.007
    for _ in range(250):
        act = np.where(~done_w)[0]
        if len(act) == 0: break
        arm_now = S_w[act, 2] >= 27.0
        if np.any(arm_now):
            ai = act[arm_now]; armed_w[ai] = True
            Sp_w[ai] = S_w[ai]; Qp_w[ai] = Q_w[ai]; elp_w[ai] = el_w[ai]; ehp_w[ai] = eh_w[ai]
            v1p_w[ai] = v1_w[ai]; K1p_w[ai] = K1_w[ai]; Q1p_w[ai] = Q1_w[ai]; e1lp_w[ai] = e1l_w[ai]; e1hp_w[ai] = e1h_w[ai]
            v2p_w[ai] = v2_w[ai]; K2p_w[ai] = K2_w[ai]; e2lp_w[ai] = e2l_w[ai]; e2hp_w[ai] = e2h_w[ai]
            tp_w[ai] = t
        res = step_batch_v2(
            S_w[act], Q_w[act], el_w[act], eh_w[act],
            v1_w[act], K1_w[act], Q1_w[act], e1l_w[act], e1h_w[act],
            v2_w[act], K2_w[act], e2l_w[act], e2h_w[act], h_w,
        )
        Sn = res[0]
        hit = armed_w[act] & (Sn[:, 2] < 27.0)
        if np.any(hit):
            hi_g = act[hit]; done_w[hi_g] = True; dt_span_w[hi_g] = t + h_w - tp_w[hi_g]
        keep = ~hit
        if np.any(keep):
            ak = act[keep]
            S_w[ak], Q_w[ak], el_w[ak], eh_w[ak], v1_w[ak], K1_w[ak], Q1_w[ak], e1l_w[ak], e1h_w[ak], v2_w[ak], K2_w[ak], e2l_w[ak], e2h_w[ak] = [r[keep] for r in res]
        t += h_w
    assert np.all(done_w), f"Wing boxes did not reach z=27: {np.sum(~done_w)}"

    sc, qc, elc, ehc = Sp_w, Qp_w, elp_w, ehp_w
    v1c, k1c, q1c, e1lc, e1hc = v1p_w, K1p_w, Q1p_w, e1lp_w, e1hp_w
    v2c, k2c, e2lc, e2hc = v2p_w, K2p_w, e2lp_w, e2hp_w
    ts = np.zeros(nz); dt_try = 0.5 * dt_span_w
    for _ in range(10):
        r1 = step_batch_v2(sc, qc, elc, ehc, v1c, k1c, q1c, e1lc, e1hc, v2c, k2c, e2lc, e2hc, dt_try)
        ok = r1[0][:, 2] >= 27.0
        if np.any(ok):
            sc[ok], qc[ok], elc[ok], ehc[ok], v1c[ok], k1c[ok], q1c[ok], e1lc[ok], e1hc[ok], v2c[ok], k2c[ok], e2lc[ok], e2hc[ok] = [r[ok] for r in r1]
            ts[ok] += dt_try[ok]
        dt_try *= 0.5

    w_u_lo = np.zeros(nz); w_u_hi = np.zeros(nz); w_w_lo = np.zeros(nz); w_w_hi = np.zeros(nz)
    w_t_lo = np.zeros(nz); w_t_hi = np.zeros(nz); w_g1_lo = np.zeros(nz); w_g1_hi = np.zeros(nz)
    w_dist = np.zeros(nz); w_sl = np.zeros(nz); w_cv = np.zeros(nz)
    for k in range(nz):
        uo, wo, to, g1o, d2, sl2, cv2, _ = project_z27_crossing(
            sc[k:k+1], qc[k:k+1], elc[k:k+1], ehc[k:k+1],
            v1c[k:k+1], k1c[k:k+1], q1c[k:k+1], e1lc[k:k+1], e1hc[k:k+1],
            v2c[k:k+1], k2c[k:k+1], e2lc[k:k+1], e2hc[k:k+1], t_base=tp_w[k] + ts[k],
        )
        w_u_lo[k], w_u_hi[k] = uo; w_w_lo[k], w_w_hi[k] = wo
        w_t_lo[k], w_t_hi[k] = to; w_g1_lo[k], w_g1_hi[k] = g1o
        w_dist[k] = d2; w_sl[k] = sl2; w_cv[k] = cv2

    def compose_col(u_edges, col_res):
        z_lo, z_hi, t1_lo, t1_hi, g1_lo, g1_hi, d1 = col_res[:7]
        M = len(z_lo)
        out_u_lo = np.zeros(M); out_u_hi = np.zeros(M)
        out_w_lo = np.zeros(M); out_w_hi = np.zeros(M)
        out_g1_lo = np.zeros(M); out_g1_hi = np.zeros(M)
        out_dist = np.zeros(M); out_sl = np.zeros(M); out_cv = np.zeros(M)
        out_t_lo = np.zeros(M); out_t_hi = np.zeros(M)
        for i in range(M):
            ov = np.where((z_edges[:-1] < z_hi[i]) & (z_edges[1:] > z_lo[i]))[0]
            assert len(ov) > 0
            out_u_lo[i] = float(np.min(w_u_lo[ov]))
            out_u_hi[i] = float(np.max(w_u_hi[ov]))
            out_w_lo[i] = float(np.min(w_w_lo[ov]))
            out_w_hi[i] = float(np.max(w_w_hi[ov]))
            g2_lo = float(np.min(w_g1_lo[ov])); g2_hi = float(np.max(w_g1_hi[ov]))
            d2_hi = float(np.max(w_dist[ov]))
            out_g1_lo[i] = s_dn(g1_lo[i] * g2_lo)
            out_g1_hi[i] = s_up(g1_hi[i] * g2_hi)
            out_dist[i] = s_up(d2_hi + s_up(d1[i] / g2_lo))
            out_sl[i] = float(np.max(w_sl[ov]))
            out_cv[i] = float(np.max(w_cv[ov]))
            out_t_lo[i] = s_dn(t1_lo[i] + float(np.min(w_t_lo[ov])))
            out_t_hi[i] = s_up(t1_hi[i] + float(np.max(w_t_hi[ov])))
        return {
            "u_lo": u_edges[:-1], "u_hi": u_edges[1:],
            "out_u_lo": out_u_lo, "out_u_hi": out_u_hi,
            "out_w_lo": out_w_lo, "out_w_hi": out_w_hi,
            "g1_lo": out_g1_lo, "g1_hi": out_g1_hi, "g1_sgn": np.zeros(M),
            "dist_hi": out_dist, "slope_hi": out_sl, "curv_hi": out_cv,
            "tau_lo": out_t_lo, "tau_hi": out_t_hi,
        }

    return compose_col(left_col_edges, cL), compose_col(right_col_edges, cR)


def certify_stage3(aU_iv, bU_iv, delta_bnd, beta_s, s2):
    t0 = time.time()
    a_out = s_dn(aU_iv[0] - delta_bnd)
    b_out = s_up(bU_iv[1] + delta_bnd)
    a_in = s_up(aU_iv[1] + delta_bnd)
    b_in = s_dn(bU_iv[0] - delta_bnd)
    assert -1.75 < a_out < a_in < U_G_HAT - COLLAR_HALF
    assert U_G_HAT + COLLAR_HALF < b_in < b_out < 1.58

    # Align grid vertices EXACTLY to a_out, a_in, b_in, b_out so outer_L / outer_R are 100% gapless!
    p1 = np.linspace(U_MIN_GLOB, -4.0, 110)
    p2a = np.linspace(-4.0, -3.1, 45)
    p2b = np.linspace(-3.1, -1.75, 190)
    p2c = np.linspace(-1.75, a_out, 6)
    p2d = np.array([a_out, a_in])
    p3 = np.linspace(a_in, U_G_HAT - 0.25, 138)
    p4 = U_G_HAT - np.geomspace(0.25, COLLAR_HALF, 140)
    left_main = np.concatenate([p1[:-1], p2a[:-1], p2b[:-1], p2c[:-1], p2d[:-1], p3[:-1], p4])

    q1 = U_G_HAT + np.geomspace(COLLAR_HALF, 0.25, 140)
    q2a = np.linspace(U_G_HAT + 0.25, 0.0, 145)
    q2b = np.linspace(0.0, b_in, 172)
    q2c = np.array([b_in, b_out])
    q2d = np.linspace(b_out, 1.58, 7)
    q3 = np.linspace(1.58, 4.0, 130)
    q4 = np.linspace(4.0, U_MAX_GLOB, 120)
    right_main = np.concatenate([q1[:-1], q2a[:-1], q2b[:-1], q2c[:-1], q2d[:-1], q3[:-1], q4])

    col_L = U_G_HAT - np.geomspace(COLLAR_HALF, DELTA_BOX, 221)
    col_R = U_G_HAT + np.geomspace(DELTA_BOX, COLLAR_HALF, 221)
    # Force exact bit-identical adjacency at collar joins!
    left_main[-1] = col_L[0]
    right_main[0] = col_R[-1]
    assert left_main[0] == U_MIN_GLOB and right_main[-1] == U_MAX_GLOB
    assert col_L[-1] == U_G_HAT - DELTA_BOX and col_R[0] == U_G_HAT + DELTA_BOX

    def get_cones(edges):
        in_core = (edges[:-1] >= -1.75 - 1e-12) & (edges[1:] <= 1.58 + 1e-12)
        return (
            np.where(in_core, ETA_N, ETA_OUT),
            np.where(in_core, ALPHA_N, ALPHA_OUT),
            np.where(in_core, K2_N, K2_OUT),
        )

    print(f"[Stage 3] Running vectorized 1-Step Global Atlas ({len(left_main)-1}+{len(right_main)-1} main + {len(col_L)-1}+{len(col_R)-1} collar)...", file=sys.stderr)
    atL = run_1step_atlas_vec(left_main, *get_cones(left_main), h_f=0.008)
    print(f"          Left main done in {time.time()-t0:.2f}s", file=sys.stderr)
    t1 = time.time()
    atR = run_1step_atlas_vec(right_main, *get_cones(right_main), h_f=0.008)
    print(f"          Right main done in {time.time()-t1:.2f}s", file=sys.stderr)
    t2 = time.time()
    atCL, atCR = run_collar_via_x1(col_L, col_R)
    print(f"          Collar (via |x|=1) done in {time.time()-t2:.2f}s (total {time.time()-t0:.2f}s)", file=sys.stderr)

    atlas = {}
    for k in atL:
        atlas[k] = np.concatenate([atL[k], atCL[k], atCR[k], atR[k]])
    n_tot = len(atlas["u_lo"])
    u_lo_a = atlas["u_lo"]; u_hi_a = atlas["u_hi"]

    # Explicit gapless coverage assertions for [U_MIN_GLOB, U_G_HAT - DELTA_BOX] and [U_G_HAT + DELTA_BOX, U_MAX_GLOB]
    n_left_tot = len(atL["u_lo"]) + len(atCL["u_lo"])
    assert u_lo_a[0] == U_MIN_GLOB and u_hi_a[n_left_tot - 1] == U_G_HAT - DELTA_BOX
    assert np.all(u_hi_a[:n_left_tot - 1] == u_lo_a[1:n_left_tot]), "Gap in left atlas!"
    assert u_lo_a[n_left_tot] == U_G_HAT + DELTA_BOX and u_hi_a[-1] == U_MAX_GLOB
    assert np.all(u_hi_a[n_left_tot:-1] == u_lo_a[n_left_tot + 1:]), "Gap in right atlas!"

    print(f"          Global range: u_out in [{float(np.min(atlas['out_u_lo'])):.4f}, {float(np.max(atlas['out_u_hi'])):.4f}] (inside [{U_MIN_GLOB}, {U_MAX_GLOB}])", file=sys.stderr)
    assert np.all(atlas["out_u_lo"] >= U_MIN_GLOB) and np.all(atlas["out_u_hi"] <= U_MAX_GLOB)
    in_N_img = (atlas["out_u_hi"] >= -1.75) & (atlas["out_u_lo"] <= 1.58)
    w_abs = np.maximum(np.abs(atlas["out_w_lo"]), np.abs(atlas["out_w_hi"]))
    max_w_N = float(np.max(w_abs[in_N_img]))
    max_sl_N = float(np.max(atlas["slope_hi"][in_N_img]))
    max_cv_N = float(np.max(atlas["curv_hi"][in_N_img]))
    max_w_all = float(np.max(w_abs))
    max_sl_all = float(np.max(atlas["slope_hi"]))
    max_cv_all = float(np.max(atlas["curv_hi"]))
    print(f"          Core N cone:  max|w|={max_w_N:.2e} (<{ETA_N}), max|h'|={max_sl_N:.4f} (<{ALPHA_N}), max|h''|={max_cv_N:.4f} (<{K2_N})", file=sys.stderr)
    print(f"          Outer  cone:  max|w|={max_w_all:.2e} (<{ETA_OUT}), max|h'|={max_sl_all:.4f} (<{ALPHA_OUT}), max|h''|={max_cv_all:.4f} (<{K2_OUT})", file=sys.stderr)
    assert max_w_N < ETA_N and max_sl_N < ALPHA_N and max_cv_N < K2_N
    assert max_w_all < ETA_OUT and max_sl_all < ALPHA_OUT and max_cv_all < K2_OUT
    assert s_up(beta_s * ALPHA_OUT) < 0.1

    # Gapless Outer DP covering ALL of [U_MIN_GLOB, a_in] (outer_L) and [b_in, U_MAX_GLOB] (outer_R)!
    outer_L = u_hi_a <= a_in + 1e-15
    outer_R = u_lo_a >= b_in - 1e-15
    outer_mask = outer_L | outer_R
    # Verify exact gapless coverage of [U_MIN_GLOB, a_in] and [b_in, U_MAX_GLOB]
    idx_oL = np.where(outer_L)[0]; idx_oR = np.where(outer_R)[0]
    assert u_lo_a[idx_oL[0]] == U_MIN_GLOB and u_hi_a[idx_oL[-1]] == a_in
    assert np.all(u_hi_a[idx_oL[:-1]] == u_lo_a[idx_oL[1:]])
    assert u_lo_a[idx_oR[0]] == b_in and u_hi_a[idx_oR[-1]] == U_MAX_GLOB
    assert np.all(u_hi_a[idx_oR[:-1]] == u_lo_a[idx_oR[1:]])

    # Left-Boundary Entry Strip: [a_out - 0.05, a_in] has g1_sgn > 0 and maps into N* in 1 step for all U < sigma_a(w)!
    left_bnd_strip = outer_L & (u_lo_a >= -1.75 - 1e-12)
    right_bnd_strip = outer_R & (u_hi_a <= 1.58 + 1e-12)
    assert np.any(left_bnd_strip) and np.any(right_bnd_strip)
    for k in np.where(left_bnd_strip)[0]:
        assert atlas["g1_sgn"][k] > 0.0, f"Left boundary strip box {k} not orientation-preserving!"
        assert atlas["out_u_lo"][k] > a_in, f"Left boundary strip box {k} image reaches a_in!"
        assert w_abs[k] < ETA_N and atlas["slope_hi"][k] < ALPHA_N
    for k in np.where(right_bnd_strip)[0]:
        assert atlas["g1_sgn"][k] < 0.0, f"Right boundary strip box {k} not orientation-reversing!"
        assert atlas["out_u_hi"][k] < b_in, f"Right boundary strip box {k} image reaches b_in!"

    cont_G_lo = np.zeros(n_tot); cont_G_hi = np.full(n_tot, np.inf)
    cont_G_pref = np.full(n_tot, np.inf)
    cont_D = np.full(n_tot, np.inf)
    cont_T_lo = np.zeros(n_tot); cont_T_hi = np.full(n_tot, np.inf)
    known = np.zeros(n_tot, dtype=bool)

    # Seed Left-Boundary Entry Strip by the Left-Boundary Entry Lemma (exact 1-step entry into N*!)
    for k in np.where(left_bnd_strip)[0]:
        cont_G_lo[k] = atlas["g1_lo"][k]; cont_G_hi[k] = atlas["g1_hi"][k]
        cont_G_pref[k] = atlas["g1_hi"][k]
        cont_D[k] = atlas["dist_hi"][k]
        cont_T_lo[k] = atlas["tau_lo"][k]; cont_T_hi[k] = atlas["tau_hi"][k]
        known[k] = True

    for it in range(36):
        changed = False
        for k in range(n_tot):
            if (not outer_mask[k]) or left_bnd_strip[k]:
                continue
            lo_img = atlas["out_u_lo"][k]; hi_img = atlas["out_u_hi"][k]
            if right_bnd_strip[k]:
                # Every outer point U > sigma_b(w) in right_bnd_strip maps strictly to U' < sigma_a(w') (cannot stop!)
                can_stop = False
                hi_cont = min(hi_img, a_in)
                need_cont_idx = np.where((u_lo_a < hi_cont) & (u_hi_a > lo_img) & outer_L)[0].tolist()
                assert len(need_cont_idx) > 0
            else:
                can_stop = (hi_img >= a_out) and (lo_img <= b_out)
                need_cont_idx = []
                if lo_img < a_in:
                    need_cont_idx.extend(np.where((u_lo_a < min(hi_img, a_in)) & (u_hi_a > lo_img) & outer_L)[0].tolist())
                if hi_img > b_in:
                    need_cont_idx.extend(np.where((u_lo_a < hi_img) & (u_hi_a > max(lo_img, b_in)) & outer_R)[0].tolist())
            if all(known[m] for m in need_cont_idx):
                rem_glo = 1.0 if can_stop else INF
                rem_ghi = 1.0 if can_stop else 0.0
                rem_gpref = 1.0
                rem_D = 0.0
                rem_tlo = 0.0 if can_stop else INF
                rem_thi = 0.0
                for m in need_cont_idx:
                    rem_glo = min(rem_glo, cont_G_lo[m])
                    rem_ghi = max(rem_ghi, cont_G_hi[m])
                    rem_gpref = max(rem_gpref, cont_G_pref[m])
                    rem_D = max(rem_D, cont_D[m])
                    rem_tlo = min(rem_tlo, cont_T_lo[m])
                    rem_thi = max(rem_thi, cont_T_hi[m])
                new_glo = s_dn(atlas["g1_lo"][k] * rem_glo)
                new_ghi = s_up(atlas["g1_hi"][k] * rem_ghi)
                new_gpref = s_up(atlas["g1_hi"][k] * rem_gpref)
                new_D = s_up(rem_D + s_up(atlas["dist_hi"][k] / rem_glo))
                new_tlo = s_dn(atlas["tau_lo"][k] + rem_tlo)
                new_thi = s_up(atlas["tau_hi"][k] + rem_thi)
                if not known[k] or new_D < cont_D[k] - 1e-12:
                    cont_G_lo[k] = new_glo; cont_G_hi[k] = new_ghi; cont_G_pref[k] = new_gpref
                    cont_D[k] = new_D; cont_T_lo[k] = new_tlo; cont_T_hi[k] = new_thi
                    known[k] = True; changed = True
        if not changed:
            break
    assert int(np.sum(known[outer_mask])) == int(np.sum(outer_mask)), f"Outer DP did not converge: {int(np.sum(~known[outer_mask]))} unresolved"
    print(f"          Outer DP converged in {it+1} sweeps ({int(np.sum(outer_mask))} outer boxes certified, gapless!)", file=sys.stderr)

    ex_lo, ex_hi = s2["ex_u_range"]
    ex_idxs = np.where((u_lo_a < ex_hi) & (u_hi_a > ex_lo) & outer_R)[0]
    assert len(ex_idxs) > 0 and all(known[m] for m in ex_idxs)
    ex_G_lo = float(np.min(cont_G_lo[ex_idxs])); ex_G_hi = float(np.max(cont_G_hi[ex_idxs]))
    ex_D_hi = float(np.max(cont_D[ex_idxs]))
    ex_T_rem_lo = float(np.min(cont_T_lo[ex_idxs])); ex_T_rem_hi = float(np.max(cont_T_hi[ex_idxs]))

    in_N_idx = np.where((u_hi_a > a_out + 1e-15) & (u_lo_a < b_out - 1e-15))[0]
    ind_glo = np.zeros(n_tot); ind_ghi = np.zeros(n_tot); ind_gpref = np.zeros(n_tot)
    ind_D = np.zeros(n_tot); ind_tlo = np.zeros(n_tot); ind_thi = np.zeros(n_tot)
    for k in in_N_idx:
        lo_img = atlas["out_u_lo"][k]; hi_img = atlas["out_u_hi"][k]
        can_stop = (hi_img >= a_out) and (lo_img <= b_out)
        need_cont_idx = []
        if lo_img < a_in:
            need_cont_idx.extend(np.where((u_lo_a < min(hi_img, a_in)) & (u_hi_a > lo_img) & outer_L)[0].tolist())
        if hi_img > b_in:
            need_cont_idx.extend(np.where((u_lo_a < hi_img) & (u_hi_a > max(lo_img, b_in)) & outer_R)[0].tolist())
        rem_glo = 1.0 if can_stop else INF
        rem_ghi = 1.0 if can_stop else 0.0
        rem_gpref = 1.0
        rem_D = 0.0; rem_tlo = 0.0 if can_stop else INF; rem_thi = 0.0
        for m in need_cont_idx:
            rem_glo = min(rem_glo, cont_G_lo[m]); rem_ghi = max(rem_ghi, cont_G_hi[m])
            rem_gpref = max(rem_gpref, cont_G_pref[m])
            rem_D = max(rem_D, cont_D[m]); rem_tlo = min(rem_tlo, cont_T_lo[m]); rem_thi = max(rem_thi, cont_T_hi[m])
        ind_glo[k] = s_dn(atlas["g1_lo"][k] * rem_glo)
        ind_ghi[k] = s_up(atlas["g1_hi"][k] * rem_ghi)
        ind_gpref[k] = s_up(atlas["g1_hi"][k] * rem_gpref)
        ind_D[k] = s_up(rem_D + s_up(atlas["dist_hi"][k] / rem_glo))
        ind_tlo[k] = s_dn(atlas["tau_lo"][k] + rem_tlo)
        ind_thi[k] = s_up(atlas["tau_hi"][k] + rem_thi)

    # 100% CERTIFIED Liouville + Chain-Rule bound on I_box = int_{S_box} |F''| / |F'|^2 dU!
    ex_g1_lo = s2["ex_g1"][0]
    g_post_lo = s_dn(ex_g1_lo * ex_G_lo)
    D_const_Sbox = s_up(
        ex_D_hi
        + s_up(s2["ex_dist_hi"] / ex_G_lo)
        + s_up(s2["C0_cube"] / g_post_lo)
        + s_up(s2["dist_in_hi"] / s_dn(s2["c_g_lo"] * g_post_lo))
    )
    ratio_sbox = s_up(s2["r1_tilde_hi"] / s_dn(s2["c_hat_in_lo"] * DELTA_BOX))
    pow_sbox = s_pow_up(max(1.0, ratio_sbox), (s2["gamma_exp"], s2["gamma_exp"]))
    int_sing_Sbox = s_up(s_up(s_up(2.0 * DELTA_BOX) / s_dn(1.0 - s2["gamma_exp"])) * pow_sbox)
    I_box = s_up(s_up(s_up(2.0 * DELTA_BOX) * D_const_Sbox) + s_up(s_up(s2["C1_cube"] / g_post_lo) * int_sing_Sbox))

    theta_lo = float(np.min(ind_glo[in_N_idx]))
    # Also check expansion inside S_box: |F'_gamma| >= dy1_dU_lo * c_g_lo * ex_g1_lo * ex_G_lo
    theta_sbox_lo = s_dn(s2["dy1_dU"][0] * s_dn(s2["c_g_lo"] * g_post_lo))
    theta_lo = min(theta_lo, theta_sbox_lo)
    assert theta_lo > 1.2, f"Expansion theta_lo={theta_lo} too small!"

    mid_N = 0.5 * (u_lo_a[in_N_idx] + u_hi_a[in_N_idx])
    L_min = s_dn(b_in - a_in)
    best_MBV = INF; best_ly = None
    for r_split in (0.01, 0.02, 0.04, 0.07, 0.10, 0.15, 0.20, 0.25):
        rm = np.abs(mid_N - U_G_HAT) >= r_split
        cm = ~rm
        if not np.any(rm): continue
        d_r = float(np.max(ind_D[in_N_idx[rm]]))
        i_c = 0.0
        for k in in_N_idx[cm]:
            i_c = s_up(i_c + s_up(s_up(u_hi_a[k] - u_lo_a[k]) * ind_D[k]))
        l_ly = s_up(s_up(1.0 / theta_lo) + s_up(i_c + I_box))
        if l_ly < 0.99:
            mbv = s_up(s_up(d_r + s_up(s_up(i_c + I_box) / L_min)) / s_dn(1.0 - l_ly))
            if mbv < best_MBV:
                best_MBV = mbv; best_ly = (r_split, d_r, i_c, l_ly)
    assert best_ly is not None, "Lasota-Yorke failed for all collar splits!"
    r_split, D_reg, I_collar, lam_LY = best_ly
    M_BV = best_MBV
    print(f"          INDUCED LY (r_split={r_split}): theta_lo={theta_lo:.5f} (1/th={1/theta_lo:.5f}), D_reg={D_reg:.4f}, I_col={I_collar:.5f}, I_box={I_box:.2e}, lam_LY={lam_LY:.5f}", file=sys.stderr)
    M_inf = s_up(s_up(1.0 / L_min) + M_BV)
    print(f"          CERTIFIED BV BOUND: M_BV <= {M_BV:.5f}, M_inf <= {M_inf:.5f}", file=sys.stderr)
    return {
        "atlas": atlas, "in_N_idx": in_N_idx,
        "ind_glo": ind_glo, "ind_ghi": ind_ghi, "ind_gpref": ind_gpref, "ind_D": ind_D,
        "ind_tlo": ind_tlo, "ind_thi": ind_thi,
        "M_BV": M_BV, "M_inf": M_inf, "theta_lo": theta_lo, "lam_LY": lam_LY, "I_box": I_box,
        "ex_G_lo": ex_G_lo, "ex_G_hi": ex_G_hi, "ex_T_rem_lo": ex_T_rem_lo, "ex_T_rem_hi": ex_T_rem_hi,
    }


# ==============================================================================
# STAGE 4: Vectorized Zero-Width Endpoint Shooting + Ulam Matrix + [lam_lo, lam_hi]
# ==============================================================================
def shoot_endpoints_to_N(u_pts, a_in, b_in, a_out, b_out, u_chart_margin, h_f=0.009):
    M = len(u_pts)
    S, Q, el, eh, _ = build_chart_boxes(u_pts, u_pts, np.full(M, ETA_N))
    done = np.zeros(M, dtype=bool); ambig = np.zeros(M, dtype=bool)
    seen_below = np.zeros(M, dtype=bool); armed = np.zeros(M, dtype=bool)
    S_prev = S.copy(); Q_prev = Q.copy(); el_prev = el.copy(); eh_prev = eh.copy()
    Y_prev_lo = np.zeros((M, 3)); Y_prev_hi = np.zeros((M, 3))
    box_lo = np.zeros((M, 3)); box_hi = np.zeros((M, 3))
    t_prev = np.zeros(M); hits_cnt = np.zeros(M, dtype=int)
    Sf = np.zeros_like(S); Qf = np.zeros_like(Q); elf = np.zeros_like(el); ehf = np.zeros_like(eh)
    tf_prev = np.zeros(M); dt_span_f = np.zeros(M)
    resolved = np.zeros(M, dtype=bool)
    out_u_lo = np.zeros(M); out_u_hi = np.zeros(M)
    out_t_lo = np.zeros(M); out_t_hi = np.zeros(M)
    # Record intermediate outer crossing intervals [(u_lo, u_hi), ...] for each endpoint (exact branch tracking!)
    inter_cross = [[] for _ in range(M)]

    t = 0.0
    for _ in range(3000):
        act = np.where(~done)[0]
        if len(act) == 0: break
        qel, qeh = iv_mat3_vec(Q[act], Q[act], el[act], eh[act])
        Y_lo = dn(S[act] + qel); Y_hi = up(S[act] + qeh)
        zl = Y_lo[:, 2]; zh = Y_hi[:, 2]
        seen_below[act[(~seen_below[act]) & (zh < 26.5)]] = True
        arm_now = seen_below[act] & (zl >= 27.0)
        if np.any(arm_now):
            ai = act[arm_now]; armed[ai] = True
            S_prev[ai] = S[ai]; Q_prev[ai] = Q[ai]; el_prev[ai] = el[ai]; eh_prev[ai] = eh[ai]
            Y_prev_lo[ai] = Y_lo[arm_now]; Y_prev_hi[ai] = Y_hi[arm_now]
            box_lo[ai] = Y_lo[arm_now]; box_hi[ai] = Y_hi[arm_now]
            t_prev[ai] = t
        res_pos = step_pos_only(S[act], Q[act], el[act], eh[act], h_f, p_ord=11, p_var=6)
        Sn, Qn, eln, ehn = res_pos[:4]
        B_lo, B_hi = res_pos[6], res_pos[7]
        # Accumulate rigorous Picard box enclosing the entire crossing from t_prev to t + h_f
        is_arm = armed[act]
        if np.any(is_arm):
            ag = act[is_arm]
            box_lo[ag] = np.minimum(box_lo[ag], B_lo[is_arm])
            box_hi[ag] = np.maximum(box_hi[ag], B_hi[is_arm])
        _, qeh2 = iv_mat3_vec(Qn, Qn, eln, ehn)
        hit = armed[act] & (up(Sn[:, 2] + qeh2[:, 2]) < 27.0)
        if np.any(hit):
            loc_hits = np.where(hit)[0]
            for loc_h in loc_hits:
                g_k = act[loc_h]
                hits_cnt[g_k] += 1
                # 100% rigorous MVT projection onto {z = 27.0} over the crossing Picard box!
                x_iv = (box_lo[g_k, 0], box_hi[g_k, 0])
                y_iv = (box_lo[g_k, 1], box_hi[g_k, 1])
                z_iv = (box_lo[g_k, 2], box_hi[g_k, 2])
                fx_b, fy_b, fz_b = lorenz_rhs(x_iv, y_iv, z_iv)
                if fz_b[1] < -1.0:
                    G1_b = s_div(fx_b, fz_b); G2_b = s_div(fy_b, fz_b)
                    dz_iv = s_sub((Y_prev_lo[g_k, 2], Y_prev_hi[g_k, 2]), (27.0, 27.0))
                    xp_iv = s_sub((Y_prev_lo[g_k, 0], Y_prev_hi[g_k, 0]), s_mul(G1_b, dz_iv))
                    yp_iv = s_sub((Y_prev_lo[g_k, 1], Y_prev_hi[g_k, 1]), s_mul(G2_b, dz_iv))
                    x_iv = (max(x_iv[0], xp_iv[0]), min(x_iv[1], xp_iv[1]))
                    y_iv = (max(y_iv[0], yp_iv[0]), min(y_iv[1], yp_iv[1]))
                wr_iv = s_sub(s_mul(E35, y_iv), s_mul(E45, x_iv))
                if wr_iv[0] > 0.0 or wr_iv[1] < 0.0:
                    ur_raw = s_add(s_mul(E35, x_iv), s_mul(E45, y_iv))
                    ur_iv = ur_raw if wr_iv[0] > 0.0 else s_neg(ur_raw)
                    u_encl_lo = s_dn(ur_iv[0] - u_chart_margin)
                    u_encl_hi = s_up(ur_iv[1] + u_chart_margin)
                else:
                    u_encl_lo = a_out; u_encl_hi = b_out
                if u_encl_hi < a_out or u_encl_lo > b_out:
                    # Strictly outside N* (100% certified!) -> record outer crossing & continue integrating
                    inter_cross[g_k].append((max(U_MIN_GLOB, u_encl_lo), min(U_MAX_GLOB, u_encl_hi)))
                elif u_encl_lo >= a_in and u_encl_hi <= b_in:
                    # Strictly inside N* (100% certified!) -> defer to single vectorized bisection at end
                    Sf[g_k] = S_prev[g_k]; Qf[g_k] = Q_prev[g_k]; elf[g_k] = el_prev[g_k]; ehf[g_k] = eh_prev[g_k]
                    tf_prev[g_k] = t_prev[g_k]; dt_span_f[g_k] = t + h_f - t_prev[g_k]
                    done[g_k] = True
                else:
                    # Crossing box overlaps boundary of N*: certify immediately via exact bisection + projection!
                    s1 = S_prev[g_k:g_k+1]; q1 = Q_prev[g_k:g_k+1]; el1 = el_prev[g_k:g_k+1]; eh1 = eh_prev[g_k:g_k+1]
                    ts1 = 0.0; dtt = 0.5 * (t + h_f - t_prev[g_k])
                    for _ in range(9):
                        r1 = step_pos_only(s1, q1, el1, eh1, dtt, p_ord=11, p_var=6)[:4]
                        if r1[0][0, 2] >= 27.0:
                            s1, q1, el1, eh1 = r1; ts1 += dtt
                        dtt *= 0.5
                    uo, _, to, _, _, _ = project_z27_crossing(s1, q1, el1, eh1, t_base=t_prev[g_k] + ts1)
                    if uo[0] >= a_in and uo[1] <= b_in:
                        out_u_lo[g_k], out_u_hi[g_k] = uo; out_t_lo[g_k], out_t_hi[g_k] = to
                        resolved[g_k] = True; done[g_k] = True
                    elif uo[1] >= a_out and uo[0] <= b_out:
                        ambig[g_k] = True; resolved[g_k] = True; done[g_k] = True
                    else:
                        inter_cross[g_k].append((max(U_MIN_GLOB, uo[0]), min(U_MAX_GLOB, uo[1])))
                if not done[g_k]:
                    armed[g_k] = False; seen_below[g_k] = False
        keep = ~done[act]
        if np.any(keep):
            ak = act[keep]
            S[ak] = Sn[keep]; Q[ak] = Qn[keep]; el[ak] = eln[keep]; eh[ak] = ehn[keep]
        t += h_f
    assert np.all(done), f"Endpoints did not return: {np.sum(~done)}"

    # Vectorized bisection for all deferred interior hits in ONE batch!
    def_idx = np.where(~resolved)[0]
    if len(def_idx) > 0:
        sc, qc, elc, ehc = Sf[def_idx], Qf[def_idx], elf[def_idx], ehf[def_idx]
        ts = np.zeros(len(def_idx)); dt_try = 0.5 * dt_span_f[def_idx]
        for _ in range(10):
            r1 = step_pos_only(sc, qc, elc, ehc, dt_try, p_ord=11, p_var=6)[:4]
            ok = r1[0][:, 2] >= 27.0
            if np.any(ok):
                sc[ok] = r1[0][ok]; qc[ok] = r1[1][ok]; elc[ok] = r1[2][ok]; ehc[ok] = r1[3][ok]
                ts[ok] += dt_try[ok]
            dt_try *= 0.5
        for loc_i, g_k in enumerate(def_idx):
            uo, _, to, _, _, _ = project_z27_crossing(sc[loc_i:loc_i+1], qc[loc_i:loc_i+1], elc[loc_i:loc_i+1], ehc[loc_i:loc_i+1], t_base=tf_prev[g_k] + ts[loc_i])
            if uo[0] >= a_in and uo[1] <= b_in:
                out_u_lo[g_k], out_u_hi[g_k] = uo; out_t_lo[g_k], out_t_hi[g_k] = to
            else:
                ambig[g_k] = True
    return out_u_lo, out_u_hi, out_t_lo, out_t_hi, hits_cnt, ambig, inter_cross


def certify_stage4(aU_iv, bU_iv, delta_bnd, s2, s3):
    t0 = time.time()
    a_out = s_dn(aU_iv[0] - delta_bnd); b_out = s_up(bU_iv[1] + delta_bnd)
    a_in = s_up(aU_iv[1] + delta_bnd); b_in = s_dn(bU_iv[0] - delta_bnd)
    L_min = s_dn(b_in - a_in)

    # Certified global bound on |U - u_r| = |m(U) * w| <= max|m(U)| * ETA_OUT over [U_MIN_GLOB, U_MAX_GLOB]
    m_grid = np.linspace(U_MIN_GLOB, U_MAX_GLOB, 41)
    m_iv_all = eval_poly_t(M_IV, (m_grid[:-1], m_grid[1:]))
    max_m_abs = float(np.max(np.maximum(np.abs(m_iv_all[0]), np.abs(m_iv_all[1]))))
    u_chart_margin = s_up(max_m_abs * ETA_OUT)

    def find_branch_hints():
        u_arr = np.concatenate([
            np.linspace(a_out + 1e-5, U_G_HAT - 0.05, 650),
            U_G_HAT - np.geomspace(0.05, 1.0e-4, 420),
            U_G_HAT + np.geomspace(1.0e-4, 0.05, 420),
            np.linspace(U_G_HAT + 0.05, b_out - 1e-5, 750),
        ])
        M = len(u_arr)
        p0 = eval_poly_t_f(PT10_NUM, PT10_DEN, u_arr, 0)
        x = 0.6 * u_arr - 0.8 * p0; y = 0.8 * u_arr + 0.6 * p0; z = np.full(M, 27.0)
        done = np.zeros(M, dtype=bool); R_cnt = np.zeros(M, dtype=int); dt = 0.005
        a_m = 0.5 * (aU_iv[0] + aU_iv[1]); b_m = 0.5 * (bU_iv[0] + bU_iv[1])
        for step_rk in range(6000):
            act = np.where(~done)[0]
            if len(act) == 0: break
            xa, ya, za = x[act], y[act], z[act]
            k1 = (10*(ya-xa), xa*(28-za)-ya, xa*ya-(8/3)*za)
            k2 = (10*(ya+0.5*dt*k1[1]-xa-0.5*dt*k1[0]), (xa+0.5*dt*k1[0])*(28-za-0.5*dt*k1[2])-(ya+0.5*dt*k1[1]), (xa+0.5*dt*k1[0])*(ya+0.5*dt*k1[1])-(8/3)*(za+0.5*dt*k1[2]))
            k3 = (10*(ya+0.5*dt*k2[1]-xa-0.5*dt*k2[0]), (xa+0.5*dt*k2[0])*(28-za-0.5*dt*k2[2])-(ya+0.5*dt*k2[1]), (xa+0.5*dt*k2[0])*(ya+0.5*dt*k2[1])-(8/3)*(za+0.5*dt*k2[2]))
            k4 = (10*(ya+dt*k3[1]-xa-dt*k3[0]), (xa+dt*k3[0])*(28-za-dt*k3[2])-(ya+dt*k3[1]), (xa+dt*k3[0])*(ya+dt*k3[1])-(8/3)*(za+dt*k3[2]))
            xn = xa + (dt/6)*(k1[0]+2*k2[0]+2*k3[0]+k4[0])
            yn = ya + (dt/6)*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
            zn = za + (dt/6)*(k1[2]+2*k2[2]+2*k3[2]+k4[2])
            cross = (step_rk > 15) & (za >= 27.0) & (zn < 27.0)
            if np.any(cross):
                ci = np.where(cross)[0]
                frac = (27.0 - za[ci]) / (zn[ci] - za[ci])
                xc = xa[ci] + frac*(xn[ci]-xa[ci]); yc = ya[ci] + frac*(yn[ci]-ya[ci])
                sg = np.where(-0.8*xc+0.6*yc > 0, 1.0, -1.0)
                ur = sg * (0.6*xc+0.8*yc); wr = sg * (-0.8*xc+0.6*yc)
                uc = ur - eval_poly_t_f(MT6_NUM, MT6_DEN, ur, 0) * (wr - eval_poly_t_f(PT10_NUM, PT10_DEN, ur, 0))
                g_ci = act[ci]; R_cnt[g_ci] += 1
                done[g_ci[(uc >= a_m) & (uc <= b_m)]] = True
            x[act], y[act], z[act] = xn, yn, zn
        jumps = [(u_arr[i], u_arr[i+1], R_cnt[i]) for i in range(M-1) if abs(u_arr[i]-U_G_HAT)>=1.1e-4 and abs(u_arr[i+1]-U_G_HAT)>=1.1e-4 and R_cnt[i]!=R_cnt[i+1]]
        if not jumps: return []
        lo_j = np.array([j[0] for j in jumps]); hi_j = np.array([j[1] for j in jumps]); r_lo = np.array([j[2] for j in jumps])
        dt_b = 0.002
        for _ in range(18):
            mid = 0.5 * (lo_j + hi_j)
            p0 = eval_poly_t_f(PT10_NUM, PT10_DEN, mid, 0)
            xm, ym, zm = 0.6*mid-0.8*p0, 0.8*mid+0.6*p0, np.full(len(mid), 27.0)
            dm = np.zeros(len(mid), dtype=bool); rm = np.zeros(len(mid), dtype=int)
            for step_rk in range(15000):
                act = np.where(~dm)[0]
                if len(act) == 0: break
                xa, ya, za = xm[act], ym[act], zm[act]
                k1 = (10*(ya-xa), xa*(28-za)-ya, xa*ya-(8/3)*za)
                k2 = (10*(ya+0.5*dt_b*k1[1]-xa-0.5*dt_b*k1[0]), (xa+0.5*dt_b*k1[0])*(28-za-0.5*dt_b*k1[2])-(ya+0.5*dt_b*k1[1]), (xa+0.5*dt_b*k1[0])*(ya+0.5*dt_b*k1[1])-(8/3)*(za+0.5*dt_b*k1[2]))
                k3 = (10*(ya+0.5*dt_b*k2[1]-xa-0.5*dt_b*k2[0]), (xa+0.5*dt_b*k2[0])*(28-za-0.5*dt_b*k2[2])-(ya+0.5*dt_b*k2[1]), (xa+0.5*dt_b*k2[0])*(ya+0.5*dt_b*k2[1])-(8/3)*(za+0.5*dt_b*k2[2]))
                k4 = (10*(ya+dt_b*k3[1]-xa-dt_b*k3[0]), (xa+dt_b*k3[0])*(28-za-dt_b*k3[2])-(ya+dt_b*k3[1]), (xa+dt_b*k3[0])*(ya+dt_b*k3[1])-(8/3)*(za+dt_b*k3[2]))
                xn = xa+(dt_b/6)*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); yn = ya+(dt_b/6)*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); zn = za+(dt_b/6)*(k1[2]+2*k2[2]+2*k3[2]+k4[2])
                cross = (step_rk > 35) & (za >= 27.0) & (zn < 27.0)
                if np.any(cross):
                    ci = np.where(cross)[0]
                    frac = (27.0-za[ci])/(zn[ci]-za[ci])
                    xc = xa[ci]+frac*(xn[ci]-xa[ci]); yc = ya[ci]+frac*(yn[ci]-ya[ci])
                    sg = np.where(-0.8*xc+0.6*yc > 0, 1.0, -1.0)
                    ur = sg*(0.6*xc+0.8*yc); wr = sg*(-0.8*xc+0.6*yc)
                    uc = ur - eval_poly_t_f(MT6_NUM, MT6_DEN, ur, 0) * (wr - eval_poly_t_f(PT10_NUM, PT10_DEN, ur, 0))
                    g_ci = act[ci]; rm[g_ci] += 1; dm[g_ci[(uc>=a_m)&(uc<=b_m)]] = True
                xm[act], ym[act], zm[act] = xn, yn, zn
            same = (rm == r_lo); lo_j = np.where(same, mid, lo_j); hi_j = np.where(same, hi_j, mid)
        return sorted((0.5 * (lo_j + hi_j)).tolist())

    at = s3["atlas"]; u_lo_a = at["u_lo"]; u_hi_a = at["u_hi"]
    ind_D = s3["ind_D"]; ind_tlo = s3["ind_tlo"]; ind_thi = s3["ind_thi"]
    ind_glo = s3["ind_glo"]; ind_ghi = s3["ind_ghi"]; ind_gpref = s3["ind_gpref"]

    branch_pts = find_branch_hints()
    SING_BIN_HALF = 2.0e-4
    guards = [(a_out, a_in + 8.0e-6), (b_in - 8.0e-6, b_out), (U_G_HAT - SING_BIN_HALF, U_G_HAT + SING_BIN_HALF)]
    for ub in branch_pts:
        if abs(ub - U_G_HAT) > SING_BIN_HALF + 1.2e-5 and ub > a_in + 1.5e-5 and ub < b_in - 1.5e-5:
            guards.append((ub - 1.0e-5, ub + 1.0e-5))
    guards.sort()
    merged = [list(guards[0])]
    for gl, gh in guards[1:]:
        if gl <= merged[-1][1] + 1e-6: merged[-1][1] = max(merged[-1][1], gh)
        else: merged.append([gl, gh])

    # Adaptive bin grid (~1550 bins -> fast shooting + super-tight 3-level Poisson coboundary bound!)
    bin_edges = [merged[0][0]]; bin_type = []
    for gl, gh in merged:
        if bin_edges[-1] < gl - 1e-12:
            cur = bin_edges[-1]
            while cur < gl - 1e-12:
                idx_a = int(np.searchsorted(u_hi_a, cur, side="right"))
                idx_a = min(max(idx_a, 0), len(u_lo_a) - 1)
                d_g = max(ind_D[idx_a] * ind_ghi[idx_a], 1.0)
                h_step = min(0.0040, max(0.00014, 0.14 / d_g))
                rem_len = gl - cur
                if rem_len <= 1.4 * h_step:
                    nxt = gl
                else:
                    nxt = cur + h_step
                bin_edges.append(float(nxt)); bin_type.append(0)
                cur = nxt
        bin_edges.append(float(gh)); bin_type.append(2 if (gl <= U_G_HAT <= gh) else 1)

    bin_edges = np.array(bin_edges); bin_type = np.array(bin_type)
    N = len(bin_type); h_bins = bin_edges[1:] - bin_edges[:-1]
    print(f"[Stage 4] {N} Ulam bins ({int(np.sum(bin_type==0))} reg, {int(np.sum(bin_type==1))} guard, 1 sing), h_max={np.max(h_bins):.5f}", file=sys.stderr)

    need_shoot = np.zeros(N + 1, dtype=bool)
    for i in range(N):
        if bin_type[i] == 0: need_shoot[i] = True; need_shoot[i + 1] = True
    shoot_idx = np.where(need_shoot)[0]
    t1 = time.time()
    su_lo, su_hi, st_lo, st_hi, sR, samb, s_ic = shoot_endpoints_to_N(bin_edges[shoot_idx], a_in, b_in, a_out, b_out, u_chart_margin, h_f=0.009)
    print(f"          Shot {len(shoot_idx)} endpoints in {time.time()-t1:.2f}s (ambig={int(np.sum(samb))}, max_d={np.max(su_hi[~samb]-su_lo[~samb]):.2e})", file=sys.stderr)

    ep_u_lo = np.zeros(N + 1); ep_u_hi = np.zeros(N + 1)
    ep_R = np.zeros(N + 1, dtype=int); ep_amb = np.ones(N + 1, dtype=bool)
    ep_ic = [[] for _ in range(N + 1)]
    ep_u_lo[shoot_idx] = su_lo; ep_u_hi[shoot_idx] = su_hi
    ep_R[shoot_idx] = sR; ep_amb[shoot_idx] = samb
    for loc_i, g_i in enumerate(shoot_idx):
        ep_ic[g_i] = s_ic[loc_i]

    # Also isolate any ambiguous endpoint (landed on boundary collar of N*) into a tiny 2e-5 guard sliver!
    amb_eps = [i for i in range(N + 1) if need_shoot[i] and ep_amb[i]]
    if amb_eps:
        sh_pts = []
        sh_info = []
        for idx_e in amb_eps:
            if idx_e > 0 and bin_type[idx_e - 1] == 0 and (bin_edges[idx_e] - bin_edges[idx_e - 1] > 4e-5):
                sh_pts.append(bin_edges[idx_e] - 2.0e-5); sh_info.append((idx_e - 1, "R"))
            if idx_e < N and bin_type[idx_e] == 0 and (bin_edges[idx_e + 1] - bin_edges[idx_e] > 4e-5):
                sh_pts.append(bin_edges[idx_e] + 2.0e-5); sh_info.append((idx_e, "L"))
        if sh_pts:
            au_lo, au_hi, _, _, aR, aamb, aic = shoot_endpoints_to_N(np.array(sh_pts), a_in, b_in, a_out, b_out, u_chart_margin, h_f=0.009)
            ins_map = {}
            for k, (bi, side) in enumerate(sh_info):
                if not aamb[k]:
                    ins_map.setdefault(bi, []).append((side, sh_pts[k], au_lo[k], au_hi[k], int(aR[k]), aic[k]))
            if ins_map:
                new_edges = [bin_edges[0]]; new_types = []
                new_ulo = [ep_u_lo[0]]; new_uhi = [ep_u_hi[0]]; new_R = [ep_R[0]]; new_amb = [ep_amb[0]]; new_ic = [ep_ic[0]]
                for i in range(N):
                    if i in ins_map:
                        items = sorted(ins_map[i], key=lambda x: x[1])
                        for side, xp, ulo_x, uhi_x, r_x, ic_x in items:
                            new_edges.append(float(xp)); new_types.append(1 if side == "L" else 0)
                            new_ulo.append(float(ulo_x)); new_uhi.append(float(uhi_x))
                            new_R.append(r_x); new_amb.append(False); new_ic.append(ic_x)
                        last_side = items[-1][0]
                        new_edges.append(float(bin_edges[i + 1])); new_types.append(1 if last_side == "R" else 0)
                        new_ulo.append(float(ep_u_lo[i + 1])); new_uhi.append(float(ep_u_hi[i + 1]))
                        new_R.append(int(ep_R[i + 1])); new_amb.append(bool(ep_amb[i + 1])); new_ic.append(ep_ic[i + 1])
                    else:
                        new_edges.append(float(bin_edges[i + 1])); new_types.append(int(bin_type[i]))
                        new_ulo.append(float(ep_u_lo[i + 1])); new_uhi.append(float(ep_u_hi[i + 1]))
                        new_R.append(int(ep_R[i + 1])); new_amb.append(bool(ep_amb[i + 1])); new_ic.append(ep_ic[i + 1])
                bin_edges = np.array(new_edges); bin_type = np.array(new_types)
                ep_u_lo = np.array(new_ulo); ep_u_hi = np.array(new_uhi)
                ep_R = np.array(new_R, dtype=int); ep_amb = np.array(new_amb, dtype=bool); ep_ic = new_ic
                N = len(bin_type); h_bins = bin_edges[1:] - bin_edges[:-1]
                print(f"          Isolated {len(amb_eps)} ambig endpoints into 2e-5 guard slivers -> N={N}", file=sys.stderr)

    # Auto-refine any regular bin where ep_R[i] != ep_R[i+1] (shrink branch boundary into ~5e-6 guard bin!)
    missed = [i for i in range(N) if bin_type[i] == 0 and (not ep_amb[i]) and (not ep_amb[i + 1]) and (ep_R[i] != ep_R[i + 1])]
    if missed:
        lo_m = np.array([bin_edges[i] for i in missed])
        hi_m = np.array([bin_edges[i + 1] for i in missed])
        r_lo_m = np.array([ep_R[i] for i in missed])
        u_lo_l = np.array([ep_u_lo[i] for i in missed]); u_hi_l = np.array([ep_u_hi[i] for i in missed])
        u_lo_r = np.array([ep_u_lo[i + 1] for i in missed]); u_hi_r = np.array([ep_u_hi[i + 1] for i in missed])
        r_hi_m = np.array([ep_R[i + 1] for i in missed])
        ic_l = [ep_ic[i] for i in missed]; ic_r = [ep_ic[i + 1] for i in missed]
        for _ in range(10):
            mid_m = 0.5 * (lo_m + hi_m)
            mu_lo, mu_hi, _, _, mR, mamb, mic = shoot_endpoints_to_N(mid_m, a_in, b_in, a_out, b_out, u_chart_margin, h_f=0.009)
            for k in range(len(missed)):
                if not mamb[k]:
                    if mR[k] == r_lo_m[k]:
                        lo_m[k] = mid_m[k]; u_lo_l[k] = mu_lo[k]; u_hi_l[k] = mu_hi[k]; ic_l[k] = mic[k]
                    elif mR[k] == r_hi_m[k]:
                        hi_m[k] = mid_m[k]; u_lo_r[k] = mu_lo[k]; u_hi_r[k] = mu_hi[k]; ic_r[k] = mic[k]
        new_edges = [bin_edges[0]]; new_types = []
        new_ulo = [ep_u_lo[0]]; new_uhi = [ep_u_hi[0]]; new_R = [ep_R[0]]; new_amb = [ep_amb[0]]; new_ic = [ep_ic[0]]
        miss_map = {idx: k for k, idx in enumerate(missed)}
        for i in range(N):
            if i in miss_map:
                k = miss_map[i]
                if lo_m[k] > bin_edges[i] + 1e-12:
                    new_edges.append(float(lo_m[k])); new_types.append(0)
                    new_ulo.append(float(u_lo_l[k])); new_uhi.append(float(u_hi_l[k]))
                    new_R.append(int(r_lo_m[k])); new_amb.append(False); new_ic.append(ic_l[k])
                new_edges.append(float(hi_m[k])); new_types.append(1)
                new_ulo.append(float(u_lo_r[k])); new_uhi.append(float(u_hi_r[k]))
                new_R.append(int(r_hi_m[k])); new_amb.append(False); new_ic.append(ic_r[k])
                if bin_edges[i + 1] > hi_m[k] + 1e-12:
                    new_edges.append(float(bin_edges[i + 1])); new_types.append(0)
                    new_ulo.append(float(ep_u_lo[i + 1])); new_uhi.append(float(ep_u_hi[i + 1]))
                    new_R.append(int(ep_R[i + 1])); new_amb.append(bool(ep_amb[i + 1])); new_ic.append(ep_ic[i + 1])
            else:
                new_edges.append(float(bin_edges[i + 1])); new_types.append(int(bin_type[i]))
                new_ulo.append(float(ep_u_lo[i + 1])); new_uhi.append(float(ep_u_hi[i + 1]))
                new_R.append(int(ep_R[i + 1])); new_amb.append(bool(ep_amb[i + 1])); new_ic.append(ep_ic[i + 1])
        bin_edges = np.array(new_edges); bin_type = np.array(new_types)
        ep_u_lo = np.array(new_ulo); ep_u_hi = np.array(new_uhi)
        ep_R = np.array(new_R, dtype=int); ep_amb = np.array(new_amb, dtype=bool); ep_ic = new_ic
        N = len(bin_type); h_bins = bin_edges[1:] - bin_edges[:-1]
        print(f"          Auto-refined {len(missed)} missed branch bins -> N={N} bins (max_guard={float(np.max(hi_m-lo_m)):.2e})", file=sys.stderr)

    u_mach = 2.0 ** (-53)
    gam_N = s_up((N + 2) * u_mach / s_dn(1.0 - (N + 2) * u_mach))
    fac_lo = s_dn(1.0 - gam_N); fac_hi = s_up(1.0 + gam_N)

    # Sparse storage for regular columns (row_idx, col_idx, val) -> 100x faster PT @ u!
    sp_rows = []; sp_cols = []; sp_vals = []
    col_sum_err_arr = np.zeros(N)
    eps_col = np.zeros(N)
    T_bin_lo = np.zeros(N); T_bin_hi = np.zeros(N)
    log_sig_lo = np.zeros(N); log_sig_hi = np.zeros(N)
    delta_log_arr = np.zeros(N)  # osc_{I_i}(ln|F'|) <= Di * span_hi for regular bins (for exact KL quadrature!)
    is_reg_final = np.zeros(N, dtype=bool)
    img_j0 = np.zeros(N, dtype=int); img_j1 = np.full(N, N - 1, dtype=int)

    at_tlo = at["tau_lo"]; at_thi = at["tau_hi"]
    at_glo = at["g1_lo"]; at_ghi = at["g1_hi"]; at_dist = at["dist_hi"]

    for i in range(N):
        if bin_type[i] == 2:
            continue
        ov = np.where((u_lo_a < bin_edges[i + 1]) & (u_hi_a > bin_edges[i]))[0]
        assert len(ov) > 0
        Di = float(np.max(ind_D[ov]))
        T_bin_lo[i] = float(np.min(ind_tlo[ov])); T_bin_hi[i] = float(np.max(ind_thi[ov]))
        glo_a = float(np.min(ind_glo[ov])); ghi_a = float(np.max(ind_ghi[ov]))
        gpref_a = float(np.max(ind_gpref[ov]))

        if (
            bin_type[i] == 0
            and (not ep_amb[i])
            and (not ep_amb[i + 1])
            and (ep_R[i] == ep_R[i + 1])
            and (s_up(gpref_a * h_bins[i]) < L_min)
        ):
            # Certified branch-free monotone diffeomorphism on bin I_i (since max_{m<=R} |P^m(I_i)| < L_min)!
            # Tighten (T_bin, glo, ghi, Di) along the ACTUAL R_0-step orbit using recorded outer crossings!
            R0 = int(ep_R[i])
            icL = ep_ic[i]; icR = ep_ic[i + 1]
            if len(icL) == R0 - 1 and len(icR) == R0 - 1:
                step_ov = [ov]
                ok_track = True
                for m_s in range(R0 - 1):
                    ml = min(icL[m_s][0], icR[m_s][0]); mh = max(icL[m_s][1], icR[m_s][1])
                    if mh <= a_in + 1e-12:
                        ov_m = np.where((u_lo_a < mh) & (u_hi_a > ml) & (u_hi_a <= a_in + 1e-12))[0]
                    elif ml >= b_in - 1e-12:
                        ov_m = np.where((u_lo_a < mh) & (u_hi_a > ml) & (u_lo_a >= b_in - 1e-12))[0]
                    else:
                        ok_track = False; break
                    if len(ov_m) == 0:
                        ok_track = False; break
                    step_ov.append(ov_m)
                if ok_track:
                    t_ex_lo = 0.0; t_ex_hi = 0.0
                    g_ex_lo = 1.0; g_ex_hi = 1.0
                    for ov_m in step_ov:
                        t_ex_lo = s_dn(t_ex_lo + float(np.min(at_tlo[ov_m])))
                        t_ex_hi = s_up(t_ex_hi + float(np.max(at_thi[ov_m])))
                        g_ex_lo = s_dn(g_ex_lo * float(np.min(at_glo[ov_m])))
                        g_ex_hi = s_up(g_ex_hi * float(np.max(at_ghi[ov_m])))
                    d_ex = 0.0; g_rem_lo = 1.0
                    for ov_m in reversed(step_ov):
                        d_m = float(np.max(at_dist[ov_m]))
                        d_ex = s_up(d_ex + s_up(d_m / g_rem_lo))
                        g_rem_lo = s_dn(g_rem_lo * float(np.min(at_glo[ov_m])))
                    T_bin_lo[i] = max(T_bin_lo[i], t_ex_lo)
                    T_bin_hi[i] = min(T_bin_hi[i], t_ex_hi)
                    assert T_bin_lo[i] <= T_bin_hi[i]
                    glo_a = max(glo_a, g_ex_lo); ghi_a = min(ghi_a, g_ex_hi)
                    Di = min(Di, d_ex)

            L_lo, L_hi = ep_u_lo[i], ep_u_hi[i]; R_lo, R_hi = ep_u_lo[i + 1], ep_u_hi[i + 1]
            if L_hi < R_lo: a_lo, a_hi, b_lo, b_hi = L_lo, L_hi, R_lo, R_hi
            elif R_hi < L_lo: a_lo, a_hi, b_lo, b_hi = R_lo, R_hi, L_lo, L_hi
            else:
                log_sig_lo[i] = s_log((glo_a, glo_a))[0]; log_sig_hi[i] = s_log((ghi_a, ghi_a))[1]
                continue
            L_hat = 0.5 * (a_lo + a_hi); R_hat = 0.5 * (b_lo + b_hi); span_hat = R_hat - L_hat
            span_lo = s_dn(b_lo - a_hi); span_hi = s_up(b_hi - a_lo)
            dL = s_up(a_hi - a_lo); dR = s_up(b_hi - b_lo)
            Delta_i = s_up(Di * span_hi)
            em1_D = s_expm1_up(Delta_i)
            ec_nonlin = s_up(0.5 * em1_D)
            ec_i = s_up(s_up(s_up(dL + dR) / s_dn(span_hat)) + s_up(ec_nonlin + s_up(8.0 * N * u_mach)))
            hi_len = h_bins[i]
            # Exact Jeffreys-KL bin-average identity for bar_l_i = (1/h_i) int_{I_i} ln|F'| du:
            #   ln(span_lo / h_i) - Delta_i * (exp(Delta_i) - 1) / 4 <= bar_l_i <= ln(span_hi / h_i)
            kl_err = s_up(s_up(Delta_i * em1_D) / 4.0)
            bar_l_lo = s_dn(s_log((s_dn(span_lo / hi_len), s_dn(span_lo / hi_len)))[0] - kl_err)
            bar_l_hi = s_log((s_up(span_hi / hi_len), s_up(span_hi / hi_len)))[1]
            log_glo = s_log((glo_a, glo_a))[0]; log_ghi = s_log((ghi_a, ghi_a))[1]
            l_lo_use = max(log_glo, bar_l_lo); l_hi_use = min(log_ghi, bar_l_hi)
            assert l_lo_use <= l_hi_use, f"bin {i} [{bin_edges[i]:.6f},{bin_edges[i+1]:.6f}] R={ep_R[i]} kl=[{bar_l_lo:.4f},{bar_l_hi:.4f}] atlas=[{log_glo:.4f},{log_ghi:.4f}]"
            log_sig_lo[i] = l_lo_use; log_sig_hi[i] = l_hi_use
            delta_log_arr[i] = min(Delta_i, s_up(log_ghi - log_glo))
            is_reg_final[i] = True
            eps_col[i] = min(2.0, ec_i)
            j0_f = max(0, int(np.searchsorted(bin_edges, a_lo, side="right")) - 1)
            j1_f = min(N - 1, int(np.searchsorted(bin_edges, b_hi, side="left")))
            assert bin_edges[j0_f] <= a_lo and bin_edges[j1_f + 1] >= b_hi
            img_j0[i] = j0_f; img_j1[i] = j1_f
            j0 = max(j0_f, int(np.searchsorted(bin_edges, L_hat, side="right")) - 1)
            j1 = min(j1_f, int(np.searchsorted(bin_edges, R_hat, side="left")))
            vals_i = []
            rows_i = []
            for j in range(j0, j1 + 1):
                ov_len = min(R_hat, bin_edges[j + 1]) - max(L_hat, bin_edges[j])
                if ov_len > 0.0:
                    rows_i.append(j); vals_i.append(ov_len / span_hat)
            cs = sum(vals_i)
            assert cs > 0.0
            vals_i = [vv / cs for vv in vals_i]
            col_sum_err_arr[i] = abs(sum(vals_i) - 1.0)
            sp_rows.extend(rows_i); sp_cols.extend([i] * len(rows_i)); sp_vals.extend(vals_i)
        else:
            log_sig_lo[i] = s_log((glo_a, glo_a))[0]; log_sig_hi[i] = s_log((ghi_a, ghi_a))[1]

    sp_rows = np.array(sp_rows, dtype=np.int32)
    sp_cols = np.array(sp_cols, dtype=np.int32)
    sp_vals = np.array(sp_vals, dtype=np.float64)
    reg_mask = is_reg_final; bad_mask = ~is_reg_final
    reg_idx = np.where(reg_mask)[0]; bad_idx = np.where(bad_mask)[0]

    def sp_P_mul(x):
        out = np.bincount(sp_rows, weights=sp_vals * x[sp_cols], minlength=N)
        if len(bad_idx) > 0:
            out += float(np.sum(x[bad_idx])) / N
        return out

    def sp_PT_mul(u):
        out = np.bincount(sp_cols, weights=sp_vals * u[sp_rows], minlength=N)
        if len(bad_idx) > 0:
            out[bad_idx] = float(np.sum(u)) / N
        return out

    v = np.ones(N) / N
    for _ in range(150):
        v = sp_P_mul(v); v /= v.sum()

    max_col_err = s_up(max(float(np.max(col_sum_err_arr)), abs(N * (1.0 / N) - 1.0)) + gam_N)
    M_BV = s3["M_BV"]; M_inf = s3["M_inf"]
    sum_h_bad = s_up(float(np.sum(h_bins[bad_mask])) * fac_hi)
    n_bad_reg = int(np.sum(bad_mask & (bin_type == 0)))
    ec_reg = up(eps_col[reg_mask] + max_col_err)

    # Exact BV quadrature error |sum_reg (int_{I_i} rho * ln|F'| du - p_i * bar_l_i)|
    # <= 0.25 * tau_l * M_BV + 0.25 * M_inf * sum_reg max(0, Delta_i * h_i - tau_l)!
    dlh = up(delta_log_arr[reg_idx] * h_bins[reg_idx])
    max_dlh = float(np.max(dlh))
    err_log_quad = s_up(0.25 * s_up(M_BV * max_dlh))
    if max_dlh > 0.0:
        for frac_t in (0.01, 0.02, 0.05, 0.10, 0.20, 0.40):
            tl = max_dlh * frac_t
            exc_l = float(np.sum(np.maximum(0.0, up(dlh - tl))))
            el_t = s_up(s_up(0.25 * s_up(tl * M_BV)) + s_up(0.25 * s_up(M_inf * s_up(exc_l * fac_hi))))
            if el_t < err_log_quad:
                err_log_quad = el_t
    print(f"          Bins: n_reg={len(reg_idx)}, n_bad_from_reg={n_bad_reg}, sum_h_bad={sum_h_bad:.5f}, err_log_quad={err_log_quad:.5f}, p95_ec={float(np.percentile(ec_reg, 95)):.4f}", file=sys.stderr)

    # Singular bin integral bounds (100% certified via Stage 2 Liouville + exit C^2 + Jensen concavity!)
    assert s3["theta_lo"] > 1.0  # Ensures ln|F'| > 0 everywhere on I_sing (used for LB!)
    sing_idx = int(np.where(bin_type == 2)[0][0])
    sing_lo, sing_hi = bin_edges[sing_idx], bin_edges[sing_idx + 1]
    assert sing_lo < U_G_HAT - DELTA_BOX and sing_hi > U_G_HAT + DELTA_BOX
    col_in_sing = np.where((u_lo_a < sing_hi) & (u_hi_a > sing_lo))[0]
    c_hat_in_lo = s2["c_hat_in_lo"]; c_in_hi = s2["dy1_dU"][1]
    arg_log = max(1.0, s_up(s2["r1_tilde_hi"] / s_dn(c_hat_in_lo * DELTA_BOX)))
    int_ln_1side = s_up(DELTA_BOX * s_up(1.0 + s_log((arg_log, arg_log))[1]))
    T_base_hi = s_up(s2["tau_in"][1] + s_up(s2["ex_tau"][1] + s3["ex_T_rem_hi"]))
    int_T_Sbox = s_up(2.0 * s_up(s_up(DELTA_BOX * T_base_hi) + s_up(int_ln_1side / s2["lam1_eff"][0])))
    F_pref_hi = s_up(c_in_hi * s_up(s2["c_g_hi"] * s_up(s2["ex_g1"][1] * s3["ex_G_hi"])))
    logF_base_hi = s_log((F_pref_hi, F_pref_hi))[1]
    logF_exp_hi = s_up(s2["d_hi"] / s2["lam1_eff"][0])
    int_logF_Sbox = s_up(2.0 * s_up(s_up(DELTA_BOX * max(0.0, logF_base_hi)) + s_up(logF_exp_hi * int_ln_1side)))
    int_T_sing_col = 0.0; int_logF_sing_col = 0.0
    for k in col_in_sing:
        ov_l = max(sing_lo, u_lo_a[k]); ov_h = min(sing_hi, u_hi_a[k])
        if ov_h > ov_l:
            w_k = s_up(ov_h - ov_l)
            int_T_sing_col = s_up(int_T_sing_col + s_up(w_k * ind_thi[k]))
            int_logF_sing_col = s_up(int_logF_sing_col + s_up(w_k * max(0.0, s_log((ind_ghi[k], ind_ghi[k]))[1])))
    sing_int_T_hi = s_up(M_inf * s_up(int_T_Sbox + int_T_sing_col))
    sing_int_logF_hi = s_up(M_inf * s_up(int_logF_Sbox + int_logF_sing_col))
    sing_p_hi = s_up(M_inf * s_up(sing_hi - sing_lo))

    # 2-Level Spike-Clipped Exact Poisson Coboundary Bound (sparse PT @ u + tau_d-split + b_clip + g_bar half-range!):
    gam_mv = s_up(gam_N * fac_hi)

    def bound_inner_a_p(a_vec, n0_steps=26, level=2):
        c_val = float(np.dot(v, a_vec))
        u_lo = dn(a_vec - c_val); u_hi = up(a_vec - c_val)
        g_lo = u_lo.copy(); g_hi = u_hi.copy()
        for _ in range(n0_steps - 1):
            err_l = up(gam_mv * sp_PT_mul(np.abs(u_lo)))
            err_h = up(gam_mv * sp_PT_mul(np.abs(u_hi)))
            u_lo = dn(sp_PT_mul(u_lo) - err_l)
            u_hi = up(sp_PT_mul(u_hi) + err_h)
            g_lo = dn(g_lo + u_lo)
            g_hi = up(g_hi + u_hi)
        err_l = up(gam_mv * sp_PT_mul(np.abs(u_lo)))
        err_h = up(gam_mv * sp_PT_mul(np.abs(u_hi)))
        u_lo = dn(sp_PT_mul(u_lo) - err_l)
        u_hi = up(sp_PT_mul(u_hi) + err_h)
        u_min = float(np.min(u_lo)); u_max = float(np.max(u_hi))

        g_min_all = float(np.min(g_lo)); g_max_all = float(np.max(g_hi))
        g_max_abs = max(abs(g_min_all), abs(g_max_all))
        R_g_all = s_up(0.5 * s_up(g_max_all - g_min_all))
        gb_err_l = s_up(gam_mv * float(np.sum(np.abs(g_lo))) / float(N))
        gb_err_h = s_up(gam_mv * float(np.sum(np.abs(g_hi))) / float(N))
        g_bar_lo = s_dn(s_dn(float(np.sum(g_lo)) / float(N)) - gb_err_l)
        g_bar_hi = s_up(s_up(float(np.sum(g_hi)) / float(N)) + gb_err_h)
        bad_col_dev = s_up(max(s_up(g_max_all - g_bar_lo), s_up(g_bar_hi - g_min_all)) + s_up(g_max_abs * max_col_err))

        rg_arr = np.full(N, R_g_all)
        cg_arr = np.full(N, g_max_abs)
        for i in reg_idx:
            j0_i = img_j0[i]; j1_i = img_j1[i]
            gl_i = float(np.min(g_lo[j0_i : j1_i + 1]))
            gh_i = float(np.max(g_hi[j0_i : j1_i + 1]))
            rg_arr[i] = s_up(0.5 * s_up(gh_i - gl_i))
            cg_arr[i] = max(abs(gl_i), abs(gh_i))

        rgh = up(rg_arr * h_bins)
        max_rgh = float(np.max(rgh))
        err_d = s_up(0.5 * s_up(M_BV * max_rgh))
        if max_rgh > 0.0:
            for frac_t in (0.01, 0.02, 0.04, 0.07, 0.12, 0.20, 0.35, 0.60):
                td = max_rgh * frac_t
                exc = float(np.sum(np.maximum(0.0, up(rgh - td))))
                ed_t = s_up(s_up(0.5 * s_up(td * M_BV)) + s_up(0.5 * s_up(M_inf * s_up(exc * fac_hi))))
                if ed_t < err_d:
                    err_d = ed_t

        b_vec = np.zeros(N)
        b_vec[reg_idx] = up(up(rg_arr[reg_idx] * ec_reg) + up(cg_arr[reg_idx] * max_col_err))
        err_c_reg = s_up(M_inf * s_up(float(np.sum(up(h_bins[reg_idx] * b_vec[reg_idx]))) * fac_hi))
        if level >= 2:
            for tau_b in (0.02, 0.05, 0.12):
                b_clip = np.minimum(b_vec, tau_b)
                _, ub_clip, _ = bound_inner_a_p(b_clip, n0_steps=n0_steps, level=1)
                b_exc = np.maximum(0.0, up(b_vec - tau_b))
                b_tail = s_up(M_inf * s_up(float(np.sum(up(h_bins * b_exc))) * fac_hi))
                cand = s_up(ub_clip + b_tail)
                if cand < err_c_reg:
                    err_c_reg = cand

        err_c_bad = s_up(s_up(M_inf * sum_h_bad) * bad_col_dev)
        tot_err = s_up(err_d + s_up(err_c_reg + err_c_bad))
        return s_dn(s_dn(c_val + u_min) - tot_err), s_up(s_up(c_val + u_max) + tot_err), (err_d, err_c_reg, err_c_bad, bad_col_dev, max(abs(u_min), abs(u_max)))

    non_sing = np.arange(N) != sing_idx
    non_sing_idx = np.where(non_sing)[0]

    def eval_phi_lo(lam_hi_v, lo_pair):
        phi_lo = dn(log_sig_lo - up(lam_hi_v * T_bin_hi))
        c_lo = float(np.dot(v[non_sing], phi_lo[non_sing]))
        lo_cut = c_lo - lo_pair[0]; hi_cut = c_lo + lo_pair[1]
        a_lo = np.clip(phi_lo, lo_cut, hi_cut); a_lo[sing_idx] = c_lo
        ip_lo, _, d_lo_info = bound_inner_a_p(a_lo)
        exc_lo = np.maximum(0.0, up(lo_cut - phi_lo[non_sing_idx]))
        tail_lo = s_up(M_inf * s_up(float(np.sum(up(h_bins[non_sing_idx] * exc_lo))) * fac_hi))
        lb = s_dn(ip_lo - s_up(abs(c_lo) * sing_p_hi) - s_up(lam_hi_v * sing_int_T_hi) - tail_lo - err_log_quad)
        return lb, d_lo_info + (tail_lo, lo_pair)

    def eval_phi_hi(lam_lo_v, hi_pair):
        phi_hi = up(log_sig_hi - dn(lam_lo_v * T_bin_lo))
        c_hi = float(np.dot(v[non_sing], phi_hi[non_sing]))
        lo_cut_h = c_hi - hi_pair[0]; hi_cut_h = c_hi + hi_pair[1]
        a_hi = np.clip(phi_hi, lo_cut_h, hi_cut_h); a_hi[sing_idx] = c_hi
        _, ip_hi, d_hi_info = bound_inner_a_p(a_hi)
        exc_hi = np.maximum(0.0, up(phi_hi[non_sing_idx] - hi_cut_h))
        tail_hi = s_up(M_inf * s_up(float(np.sum(up(h_bins[non_sing_idx] * exc_hi))) * fac_hi))
        ub = s_up(ip_hi + s_up(abs(c_hi) * sing_p_hi) + sing_int_logF_hi + tail_hi + err_log_quad)
        return ub, d_hi_info + (tail_hi, hi_pair)

    # Pick optimal asymmetric clipping pairs ONCE at lam = 0.9056 (fast!), then reuse during bisection!
    best_lo_pair = (1.6, 0.5); best_lb0 = NINF; info_lo0 = None
    for lp in ((0.8, 0.45), (1.2, 0.45), (1.6, 0.5), (2.0, 0.55), (2.5, 0.7)):
        lb_t, il_t = eval_phi_lo(0.9056, lp)
        if lb_t > best_lb0:
            best_lb0 = lb_t; best_lo_pair = lp; info_lo0 = il_t
    best_hi_pair = (0.45, 0.45); best_ub0 = INF; info_hi0 = None
    for hp in ((0.35, 0.35), (0.45, 0.45), (0.6, 0.55), (0.7, 0.8)):
        ub_t, ih_t = eval_phi_hi(0.9056, hp)
        if ub_t < best_ub0:
            best_ub0 = ub_t; best_hi_pair = hp; info_hi0 = ih_t

    gap_log = float(np.dot(v[non_sing], (log_sig_hi - log_sig_lo)[non_sing]))
    gap_T = float(np.dot(v[non_sing], (T_bin_hi - T_bin_lo)[non_sing]))
    print(f"          Observable gaps: E_v[dlog]={gap_log:.4f}, E_v[dT]={gap_T:.4f}, E_v[T]={float(np.dot(v[non_sing], T_bin_lo[non_sing])):.3f}", file=sys.stderr)
    print(f"          Poisson-KL @ 0.9056: lb={best_lb0:+.5f}, ub={best_ub0:+.5f} | lo(d={info_lo0[0]:.4f}, cr={info_lo0[1]:.4f}, cb={info_lo0[2]:.4f}, dev={info_lo0[3]:.3f}, tail={info_lo0[5]:.4f}, Mc={info_lo0[6]})", file=sys.stderr)
    print(f"                               hi(d={info_hi0[0]:.4f}, cr={info_hi0[1]:.4f}, cb={info_hi0[2]:.4f}, dev={info_hi0[3]:.3f}, tail={info_hi0[5]:.4f}, Mc={info_hi0[6]})", file=sys.stderr)
    assert eval_phi_lo(0.75, best_lo_pair)[0] > 0.0 and eval_phi_hi(1.05, best_hi_pair)[0] < 0.0
    lo, hi = 0.75, 0.92
    for _ in range(15):
        mid = 0.5 * (lo + hi)
        if eval_phi_lo(mid, best_lo_pair)[0] > 0.0: lo = mid
        else: hi = mid
    lam_lo_cert = lo
    lo, hi = 0.89, 1.05
    for _ in range(15):
        mid = 0.5 * (lo + hi)
        if eval_phi_hi(mid, best_hi_pair)[0] < 0.0: hi = mid
        else: lo = mid
    lam_hi_cert = hi

    p_lo = int(math.floor(lam_lo_cert * 10000)); p_hi = int(math.ceil(lam_hi_cert * 10000))
    while eval_phi_lo(iv_rat(p_lo, 10000)[1], best_lo_pair)[0] <= 0.0: p_lo -= 1
    while eval_phi_hi(iv_rat(p_hi, 10000)[0], best_hi_pair)[0] >= 0.0: p_hi += 1
    lb_c = eval_phi_lo(iv_rat(p_lo, 10000)[1], best_lo_pair)[0]
    ub_c = eval_phi_hi(iv_rat(p_hi, 10000)[0], best_hi_pair)[0]
    assert lb_c > 0.0 and ub_c < 0.0
    f_lo = Fraction(p_lo, 10000); f_hi = Fraction(p_hi, 10000)
    print(f"[Stage 4] CERTIFIED ENCLOSURE in {time.time()-t0:.2f}s:", file=sys.stderr)
    print(f"          lambda_1 in [{f_lo}, {f_hi}] = [{float(f_lo):.4f}, {float(f_hi):.4f}] (width = {float(f_hi - f_lo):.4f})", file=sys.stderr)
    print(f"          Margins: LB_int={lb_c:+.6f} > 0, UB_int={ub_c:+.6f} < 0", file=sys.stderr)
    return f_lo, f_hi


def main():
    t_start = time.time()
    aU_iv, bU_iv, delta_bnd, beta_s = certify_stage1()
    s2 = certify_stage2()
    s3 = certify_stage3(aU_iv, bU_iv, delta_bnd, beta_s, s2)
    f_lo, f_hi = certify_stage4(aU_iv, bU_iv, delta_bnd, s2, s3)
    print(f"TOTAL RUNTIME: {time.time() - t_start:.2f}s", file=sys.stderr)
    print(json.dumps({"interval": [f"{f_lo.numerator}/{f_lo.denominator}", f"{f_hi.numerator}/{f_hi.denominator}"]}))


if __name__ == "__main__":
    main()
