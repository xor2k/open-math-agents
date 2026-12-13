#!/usr/bin/env python3
"""
Rigorous computer-assisted enclosure of the steepness s_ext = H / lambda
of the extreme (120-degree corner) periodic Stokes wave on deep water.

Method:
  1. Limiting Nekrasov singular integral equation on C([0, pi]):
       theta(s) = T(theta)(s) := (1 / (3*pi)) int_0^pi K(s, t) * (sin(theta(t)) / I(theta)(t)) dt,
     where K(s, t) = ln|sin((s+t)/2) / sin((s-t)/2)| and I(theta)(t) = int_0^t sin(theta(u)) du.
  2. Exact conjugate-operator reformulation:
       T(theta)(s) = (pi - s)/6 - (1/3) C[ln(I(theta)(t) / sin(t/2))](s),
     where C is the periodic Hilbert transform (cos(nt) -> sin(nt), 1 -> 0).
  3. Analytic-conjugate basis with explicit Grant/Stokes corner powers:
       G(t) = sum_{k=1}^K gamma_k (2 sin(t/2))^{alpha_k} cos(alpha_k (pi - t)/2) + sum_{n=1}^M b_n cos(n t),
       theta_bar(s) = (pi - s)/6 - (1/3) C[G](s)
                    = (pi - s)/6 + (1/3) sum_{k=1}^K gamma_k (2 sin(s/2))^{alpha_k} sin(alpha_k (pi - s)/2)
                                 - (1/3) sum_{n=1}^M b_n sin(n s).
     Then T(theta_bar) - theta_bar = -(1/3) C[r], where r(t) = ln(I_bar(t)/sin(t/2)) - G(t).
     By Parseval + Cauchy-Schwarz on the even H^1(-pi, pi) function r(t):
       ||T(theta_bar) - theta_bar||_inf <= (1/3) * sqrt(pi/3) * ||r'||_{L^2(0, pi)}.
  4. Direct Banach contraction in C([0, pi]) (supremum norm):
     Splitting the Frechet derivative kernel K_{theta_bar}(s, u) into the exact closed-form
     kernel (sin(s/2)/I_bar(s)) K_0(s, u) plus a smooth remainder gives a 1D-integral bound
       ||DT(theta_bar)||_{L^inf -> L^inf} <= q0 < 1
     verified over all s in (0, pi) via rigorous outward-rounded interval arithmetic (using only
     IEEE-754 +, -, *, /, sqrt and Taylor-bounded transcendentals, with zero trust in libm).
     Combined with the explicit Lipschitz bound ||DT(theta) - DT(theta_bar)||_inf <= A * ||theta - theta_bar||_inf
     (using (1/(3*pi)) int_0^pi K(s, t)/t dt <= 1), the Banach Fixed-Point Theorem yields a unique
     fixed point theta* in B_rho(theta_bar) with ||theta* - theta_bar||_inf <= r_star < 1e-9.
  5. A posteriori positivity theta*(s) > 0 on (0, pi) + global uniqueness (Kobayashi 2010,
     IMA J. Appl. Math. 75, 647-660) identify theta* as the unique extreme Stokes wave.
  6. Rigorous interval enclosure of
       s_ext = H / lambda = 3 * (I*(pi))^(2/3) / (4 * int_0^pi cos(theta*(s)) / (I*(s))^(1/3) ds).
"""

import json
import math
import sys
import time
from fractions import Fraction
import numpy as np

# Hardcoded exact float64 basis exponents and coefficients (K=12 singular powers, M=50 cosine modes)
ALPHAS = [0.8026790737666899, 1.6053581475333798, 1.8026790737666898, 2.4080372213000696, 2.6053581475333796, 2.80267907376669, 2.906590895272264, 3.2107162950667596, 3.4080372213000696, 3.6053581475333796, 3.709269969038954, 4.013395368833449]
GAMMAS = [-0.6734074060189981, 0.031679357445530305, -0.27025176273650475, 0.0058462213807403745, 0.014855941310497998, -0.18356876756680485, 0.21915958570205482, 0.2781445064602435, -0.1630449999402356, -0.07343825360357592, 0.0876906173840488, -0.03446997568757179]
BS = [-0.4184462303860246, -0.22808389560609174, 0.08424473925066137, 0.03020167119780061, 0.00015097422978506707, 3.480277691576337e-05, 9.314188537672043e-06, 3.0129388799049553e-06, 1.1252574229205903e-06, 4.6865477189388504e-07, 2.1247371031973192e-07, 1.0307921287944537e-07, 5.2846397634242806e-08, 2.8362882470868665e-08, 1.5820618449741934e-08, 9.11905195042026e-09, 5.406705917096285e-09, 3.285048825655819e-09, 2.0390350422587414e-09, 1.2895696464617192e-09, 8.291535863250647e-10, 5.40956703600574e-10, 3.5752169739906327e-10, 2.3901032771949863e-10, 1.614127327167549e-10, 1.0999058195021028e-10, 7.554503030763033e-11, 5.224712461133349e-11, 3.6351960815535386e-11, 2.5423060064748477e-11, 1.7856827071326428e-11, 1.2586644235467256e-11, 8.896151409472185e-12, 6.29995706203034e-12, 4.466476236440421e-12, 3.1675188744903053e-12, 2.244975872575166e-12, 1.588620457500203e-12, 1.121181656958961e-12, 7.882167499869891e-13, 5.511957242607448e-13, 3.8274703780542924e-13, 2.633527465014259e-13, 1.7906564162638753e-13, 1.1988640108803427e-13, 7.863943170169477e-14, 5.01702963671784e-14, 3.07684001288493e-14, 1.7771461258763257e-14, 9.260071652343865e-15]


# ==============================================================================
# 1. Self-contained IEEE-754 outward-rounded interval arithmetic (no libm trust)
# ==============================================================================
def dn(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo_a = np.asarray(lo, dtype=np.float64)
        hi_a = lo_a if hi is None else np.asarray(hi, dtype=np.float64)
        if not (np.all(np.isfinite(lo_a)) and np.all(np.isfinite(hi_a)) and np.all(lo_a <= hi_a)):
            raise ValueError("Invalid interval (NaN, Inf, or lo > hi)")
        self.lo = lo_a
        self.hi = hi_a

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __add__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(dn(self.lo + o.lo), up(self.hi + o.hi))

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __rsub__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return o.__sub__(self)

    def __mul__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        p1, p2, p3, p4 = a * c, a * d, b * c, b * d
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return IV(dn(lo), up(hi))

    def __rmul__(self, o):
        return self.__mul__(o)

    def __truediv__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        if not np.all((o.lo > 0.0) | (o.hi < 0.0)):
            raise ZeroDivisionError("Interval division by zero")
        inv = IV(dn(1.0 / o.hi), up(1.0 / o.lo))
        return self * inv

    def __rtruediv__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return o.__truediv__(self)

    def sqr(self):
        lo = np.where((self.lo <= 0.0) & (self.hi >= 0.0), 0.0,
                      np.minimum(self.lo * self.lo, self.hi * self.hi))
        hi = np.maximum(self.lo * self.lo, self.hi * self.hi)
        return IV(dn(lo), up(hi))

    def abs_max(self):
        return np.maximum(np.abs(self.lo), np.abs(self.hi))

    def abs_iv(self):
        lo = np.where((self.lo <= 0.0) & (self.hi >= 0.0), 0.0,
                      np.minimum(np.abs(self.lo), np.abs(self.hi)))
        hi = np.maximum(np.abs(self.lo), np.abs(self.hi))
        return IV(lo, hi)


def _frac_atan(p, q, terms=22):
    x = Fraction(p, q)
    x2 = x * x
    s = Fraction(0)
    pw = x
    for k in range(terms):
        t = pw / (2 * k + 1)
        s = s + t if k % 2 == 0 else s - t
        pw *= x2
    rem = abs(pw / (2 * terms + 1))
    return s - rem, s + rem


def _frac_ln2(terms=25):
    s = Fraction(0)
    pw = Fraction(1, 3)
    for k in range(terms):
        s += 2 * pw / (2 * k + 1)
        pw *= Fraction(1, 9)
    rem = 2 * pw * Fraction(9, 8) / (2 * terms + 1)
    return s, s + rem


_a1_lo, _a1_hi = _frac_atan(1, 5, 22)
_a2_lo, _a2_hi = _frac_atan(1, 239, 10)
PI = IV(dn(float(16 * _a1_lo - 4 * _a2_hi)), up(float(16 * _a1_hi - 4 * _a2_lo)))
_ln2_lo, _ln2_hi = _frac_ln2(25)
LN2 = IV(dn(float(_ln2_lo)), up(float(_ln2_hi)))
SQRT2 = IV(dn(math.sqrt(2.0)), up(math.sqrt(2.0)))
SQRT3 = IV(dn(math.sqrt(3.0)), up(math.sqrt(3.0)))
assert float((SQRT2 * SQRT2).lo) <= 2.0 <= float((SQRT2 * SQRT2).hi)
assert float((SQRT3 * SQRT3).lo) <= 3.0 <= float((SQRT3 * SQRT3).hi)
INV3 = IV(1.0) / IV(3.0)
INV6 = IV(1.0) / IV(6.0)
PI6 = PI * INV6


def iv_sqrt(x):
    assert np.all(x.lo >= 0.0)
    return IV(dn(np.sqrt(x.lo)), up(np.sqrt(x.hi)))


_SIN_C = [IV(dn(float(Fraction((-1) ** j, math.factorial(2 * j + 1)))),
             up(float(Fraction((-1) ** j, math.factorial(2 * j + 1))))) for j in range(10)]
_COS_C = [IV(dn(float(Fraction((-1) ** j, math.factorial(2 * j)))),
             up(float(Fraction((-1) ** j, math.factorial(2 * j))))) for j in range(10)]
_LOG_C = [IV(dn(float(Fraction(2, 2 * j + 1))),
             up(float(Fraction(2, 2 * j + 1)))) for j in range(10)]
_EXP_C = [IV(dn(float(Fraction(1, math.factorial(j)))),
             up(float(Fraction(1, math.factorial(j))))) for j in range(16)]


def _sin_cos_pt(x_arr):
    x = np.asarray(x_arr, dtype=np.float64)
    k = np.rint(x * (2.0 / math.pi)).astype(np.int64)
    r = IV(x) - IV(k.astype(np.float64)) * (PI * IV(0.5))
    assert np.all(r.abs_max() <= 0.8)
    r2 = r.sqr()
    s_acc = _SIN_C[-1]
    c_acc = _COS_C[-1]
    for j in range(len(_SIN_C) - 2, -1, -1):
        s_acc = s_acc * r2 + _SIN_C[j]
        c_acc = c_acc * r2 + _COS_C[j]
    # Remainder bounds: 0.8^21 / 21! < 1.9e-22 < 1e-20; 0.8^20 / 20! < 4.8e-21 < 1e-20
    sr = r * s_acc + IV(-1e-20, 1e-20)
    cr = c_acc + IV(-1e-20, 1e-20)
    q = k & 3
    s_lo = np.select([q == 0, q == 1, q == 2, q == 3], [sr.lo, cr.lo, -sr.hi, -cr.hi])
    s_hi = np.select([q == 0, q == 1, q == 2, q == 3], [sr.hi, cr.hi, -sr.lo, -cr.lo])
    c_lo = np.select([q == 0, q == 1, q == 2, q == 3], [cr.lo, -sr.hi, -cr.hi, sr.lo])
    c_hi = np.select([q == 0, q == 1, q == 2, q == 3], [cr.hi, -sr.lo, -cr.lo, sr.hi])
    return IV(np.maximum(s_lo, -1.0), np.minimum(s_hi, 1.0)), IV(np.maximum(c_lo, -1.0), np.minimum(c_hi, 1.0))


def iv_sin(x):
    s_lo_iv, _ = _sin_cos_pt(x.lo)
    s_hi_iv, _ = _sin_cos_pt(x.hi)
    lo = np.minimum(s_lo_iv.lo, s_hi_iv.lo)
    hi = np.maximum(s_lo_iv.hi, s_hi_iv.hi)
    two_pi = IV(2.0) * PI
    half_pi = PI * IV(0.5)
    t = (x - half_pi) / two_pi
    has_max = np.floor(t.hi) >= np.ceil(t.lo)
    u = (x + half_pi) / two_pi
    has_min = np.floor(u.hi) >= np.ceil(u.lo)
    hi = np.where(has_max, 1.0, hi)
    lo = np.where(has_min, -1.0, lo)
    return IV(lo, hi)


def iv_cos(x):
    return iv_sin(x + PI * IV(0.5))


def _log_pt(x_arr):
    x = np.asarray(x_arr, dtype=np.float64)
    assert np.all(x > 0.0)
    m, e = np.frexp(x)
    small = m < 0.7071067811865476
    m = np.where(small, m * 2.0, m)
    e = np.where(small, e - 1, e)
    m_iv = IV(m)
    u = (m_iv - IV(1.0)) / (m_iv + IV(1.0))
    assert np.all(u.abs_max() <= 0.173)
    u2 = u.sqr()
    acc = _LOG_C[-1]
    for j in range(len(_LOG_C) - 2, -1, -1):
        acc = acc * u2 + _LOG_C[j]
    # Remainder <= 2 * 0.173^21 / (21 * (1 - 0.173^2)) < 1e-17 < 2e-17
    return u * acc + IV(-2e-17, 2e-17) + IV(e.astype(np.float64)) * LN2


def iv_log(x):
    assert np.all(x.lo > 0.0)
    return IV(_log_pt(x.lo).lo, _log_pt(x.hi).hi)


def _exp_pt(x_arr):
    x = np.asarray(x_arr, dtype=np.float64)
    k = np.rint(x / math.log(2.0)).astype(np.int64)
    r = IV(x) - IV(k.astype(np.float64)) * LN2
    assert np.all(r.abs_max() <= 0.36)
    acc = _EXP_C[-1]
    for j in range(len(_EXP_C) - 2, -1, -1):
        acc = acc * r + _EXP_C[j]
    # Remainder <= exp(0.36) * 0.36^16 / 16! < 6e-21 < 1e-19
    acc = acc + IV(-1e-19, 1e-19)
    return IV(np.ldexp(acc.lo, k), np.ldexp(acc.hi, k))


def iv_exp(x):
    return IV(_exp_pt(x.lo).lo, _exp_pt(x.hi).hi)


def iv_pow_const(x, a):
    assert np.all(x.lo > 0.0)
    return iv_exp(IV(a) * iv_log(x))


def iv_pow_iv(x, a_iv):
    assert np.all(x.lo > 0.0)
    return iv_exp(a_iv * iv_log(x))


# ==============================================================================
# 2. Degree-4 Taylor Jet arithmetic on IV
# ==============================================================================
class Jet4:
    __slots__ = ("c",)

    def __init__(self, c0, c1=None, c2=None, c3=None, c4=None):
        z = IV(np.zeros_like(c0.lo))
        self.c = (c0, z if c1 is None else c1, z if c2 is None else c2,
                  z if c3 is None else c3, z if c4 is None else c4)

    @staticmethod
    def var(x_iv):
        o = IV(np.ones_like(x_iv.lo))
        z = IV(np.zeros_like(x_iv.lo))
        return Jet4(x_iv, o, z, z, z)

    def __add__(self, o):
        if isinstance(o, Jet4):
            return Jet4(*(self.c[k] + o.c[k] for k in range(5)))
        return Jet4(self.c[0] + o, self.c[1], self.c[2], self.c[3], self.c[4])

    def __sub__(self, o):
        if isinstance(o, Jet4):
            return Jet4(*(self.c[k] - o.c[k] for k in range(5)))
        return Jet4(self.c[0] - o, self.c[1], self.c[2], self.c[3], self.c[4])

    def __neg__(self):
        return Jet4(*(-self.c[k] for k in range(5)))

    def __mul__(self, o):
        if isinstance(o, Jet4):
            a, b = self.c, o.c
            return Jet4(
                a[0] * b[0],
                a[0] * b[1] + a[1] * b[0],
                a[0] * b[2] + a[1] * b[1] + a[2] * b[0],
                a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0],
                a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0],
            )
        return Jet4(*(self.c[k] * o for k in range(5)))

    def __truediv__(self, o):
        if not isinstance(o, Jet4):
            return Jet4(*(self.c[k] / o for k in range(5)))
        a, b = self.c, o.c
        q0 = a[0] / b[0]
        q1 = (a[1] - q0 * b[1]) / b[0]
        q2 = (a[2] - q0 * b[2] - q1 * b[1]) / b[0]
        q3 = (a[3] - q0 * b[3] - q1 * b[2] - q2 * b[1]) / b[0]
        q4 = (a[4] - q0 * b[4] - q1 * b[3] - q2 * b[2] - q3 * b[1]) / b[0]
        return Jet4(q0, q1, q2, q3, q4)


def jet_sin_cos(u):
    s = [None] * 5
    c = [None] * 5
    s[0] = iv_sin(u.c[0])
    c[0] = iv_cos(u.c[0])
    for k in range(1, 5):
        sk = IV(np.zeros_like(s[0].lo))
        ck = IV(np.zeros_like(s[0].lo))
        for j in range(1, k + 1):
            ju = IV(float(j)) * u.c[j]
            sk = sk + ju * c[k - j]
            ck = ck - ju * s[k - j]
        inv_k = IV(1.0) / IV(float(k))
        s[k] = sk * inv_k
        c[k] = ck * inv_k
    return Jet4(*s), Jet4(*c)


def jet_pow_iv(u, a_iv):
    w = [None] * 5
    w[0] = iv_pow_iv(u.c[0], a_iv)
    for k in range(1, 5):
        acc = IV(np.zeros_like(w[0].lo))
        for j in range(1, k + 1):
            coef = a_iv * IV(float(j)) - IV(float(k - j))
            acc = acc + coef * u.c[j] * w[k - j]
        w[k] = acc / (IV(float(k)) * u.c[0])
    return Jet4(*w)


# ==============================================================================
# 3. Evaluate dtheta_bar = theta_bar - pi/6, ds = sin(theta_bar) - 1/2, and G'
# ==============================================================================
def eval_dtheta_and_Gp_jet(t_iv):
    K = len(ALPHAS)
    M = len(BS)
    t = Jet4.var(t_iv)
    half_t = t * IV(0.5)
    s_half, c_half = jet_sin_cos(half_t)
    s2 = s_half * IV(2.0)
    pi_minus_t = (-t) + PI
    dth = t * (-INV6)
    z = IV(np.zeros_like(t_iv.lo))
    Gp = Jet4(z, z, z, z, z)
    for k in range(K):
        a = ALPHAS[k]
        g = IV(GAMMAS[k])
        ang = pi_minus_t * IV(0.5 * a)
        s_ang, c_ang = jet_sin_cos(ang)
        p_a = jet_pow_iv(s2, IV(a))
        dth = dth + (p_a * s_ang) * (g * INV3)
        p_am1 = p_a / s2
        cos_diff = c_ang * c_half + s_ang * s_half
        Gp = Gp + (p_am1 * cos_diff) * (g * IV(a))
    sn1 = (s_half * c_half) * IV(2.0)
    cn1 = c_half * c_half - s_half * s_half
    sn, cn = sn1, cn1
    for n in range(1, M + 1):
        bn = IV(BS[n - 1])
        dth = dth - sn * (bn * INV3)
        Gp = Gp - sn * (bn * IV(float(n)))
        if n < M:
            sn, cn = sn * cn1 + cn * sn1, cn * cn1 - sn * sn1
    return dth, Gp, s_half, c_half


def eval_ds_and_Gp(x_iv):
    dth, Gp, sh, ch = eval_dtheta_and_Gp_jet(x_iv)
    hd = dth * IV(0.5)
    s_hd, _ = jet_sin_cos(hd)
    _, c_p6 = jet_sin_cos(hd + PI6)
    ds = (s_hd * c_p6) * IV(2.0)
    return ds, Gp, sh, ch, dth


def eval_h_cot_jet(x_iv, sh, ch):
    t = Jet4.var(x_iv)
    direct = (ch / (sh * IV(2.0))) - (Jet4(IV(np.ones_like(x_iv.lo))) / t)
    t2 = t * t
    t3 = t2 * t
    t5 = t3 * t2
    poly = (t * (IV(-1.0) / IV(12.0))
            - t3 * (IV(1.0) / IV(720.0))
            - t5 * (IV(1.0) / IV(30240.0)))
    tx = IV(np.minimum(x_iv.hi, 1e-2))
    # Tail from -t^7/1209600 onward has ratio <= t^2/(4*pi^2) < 3e-6, so |R^(k)/k!| <= C(7,k)*t^{7-k}/1e6
    rems = [
        (iv_pow_const(tx, 7.0) / IV(1e6)).hi,
        (iv_pow_const(tx, 6.0) * IV(7.0 / 1e6)).hi,
        (iv_pow_const(tx, 5.0) * IV(21.0 / 1e6)).hi,
        (iv_pow_const(tx, 4.0) * IV(35.0 / 1e6)).hi,
        (iv_pow_const(tx, 3.0) * IV(35.0 / 1e6)).hi,
    ]
    use_taylor = x_iv.hi <= 1e-2
    out_c = []
    for k in range(5):
        lo = np.where(use_taylor, dn(poly.c[k].lo - rems[k]), direct.c[k].lo)
        hi = np.where(use_taylor, up(poly.c[k].hi + rems[k]), direct.c[k].hi)
        out_c.append(IV(lo, hi))
    return Jet4(*out_c)


def eval_rp_jet(x_iv, ds_j, dI_j, Gp_j, sh_j, ch_j):
    t = Jet4.var(x_iv)
    I_j = t * IV(0.5) + dI_j
    num = t * ds_j - dI_j
    den = t * I_j
    hcot = eval_h_cot_jet(x_iv, sh_j, ch_j)
    return (num / den) - hcot - Gp_j


def main():
    t0_start = time.time()
    K = len(ALPHAS)
    M = len(BS)

    # --------------------------------------------------------------------------
    # Step 2A: Analytic bound on tip [0, delta] (delta = 1e-10)
    # --------------------------------------------------------------------------
    delta = 1e-10
    delta_iv = IV(delta)
    a1 = ALPHAS[0]
    g1 = IV(GAMMAS[0])
    s_pa1 = iv_sin(PI * IV(0.5 * a1))
    c_pa1 = iv_cos(PI * IV(0.5 * a1))
    c1 = g1 * INV3 * s_pa1

    lin_sum = IV(0.0)
    cub_sum = IV(0.0)
    g_n2_sum = IV(0.0)
    for n in range(1, M + 1):
        bn = IV(BS[n - 1])
        lin_sum = lin_sum + IV(float(n)) * bn
        cub_sum = cub_sum + IV(float(n ** 3)) * IV(abs(BS[n - 1]))
        g_n2_sum = g_n2_sum + IV(float(n ** 2)) * IV(abs(BS[n - 1]))
    eps_lin = float((IV(-1.0) * INV6 - lin_sum * INV3).abs_max())

    # Concave MVT: for u = 2*sin(t/2)/t >= u_lo = 1 - delta^2/24, 1 - u^a1 <= a1 * u_lo^{a1-1} * (t^2/24)
    u_lo_iv = IV(1.0) - delta_iv.sqr() / IV(24.0)
    c_u_pow = IV(a1) * iv_pow_const(u_lo_iv, a1 - 1.0) / IV(24.0)
    rem_k1_dth = float((IV(abs(GAMMAS[0])) * INV3 * (IV(0.5 * a1) + c_u_pow * delta_iv)
                        * iv_pow_const(delta_iv, 1.0 - a1)).hi)
    rem_kge2_dth = 0.0
    for k in range(1, K):
        ak = ALPHAS[k]
        assert ak >= 2.0 * a1 - 1e-14
        pw_diff = max(0.0, ak - 2.0 * a1)
        term = float((IV(abs(GAMMAS[k])) * INV3 * (IV(1.0) if pw_diff == 0.0 else iv_pow_const(delta_iv, pw_diff))).hi)
        rem_kge2_dth = up(rem_kge2_dth + term)
    rem_cub_dth = float(((cub_sum / IV(18.0)) * iv_pow_const(delta_iv, 3.0 - 2.0 * a1)).hi)
    A_theta = up(up(rem_k1_dth + rem_kge2_dth) + rem_cub_dth)

    M_th = float((IV(float(c1.abs_max())) + IV(eps_lin) * iv_pow_const(delta_iv, 1.0 - a1)
                  + IV(A_theta) * iv_pow_const(delta_iv, a1)).hi)
    B1 = float((SQRT3 * IV(0.5) * IV(eps_lin)).hi)
    B2 = float((SQRT3 * IV(0.5) * IV(A_theta) + IV(0.5) * IV(M_th).sqr()).hi)
    c_dI1 = SQRT3 * IV(0.5) * c1 / IV(a1 + 1.0)
    E_I_delta = float((IV(0.5 * B1) * delta_iv.sqr()
                       + (IV(B2) / IV(2.0 * a1 + 1.0)) * iv_pow_const(delta_iv, 2.0 * a1 + 1.0)).hi)
    dI_delta = c_dI1 * iv_pow_const(delta_iv, a1 + 1.0) + IV(-E_I_delta, E_I_delta)
    M_I = float((IV(float(c_dI1.abs_max())) + IV(0.5 * B1) * iv_pow_const(delta_iv, 1.0 - a1)
                 + (IV(B2) / IV(2.0 * a1 + 1.0)) * iv_pow_const(delta_iv, a1)).hi)
    d0 = float((IV(0.5) - IV(M_I) * iv_pow_const(delta_iv, a1)).lo)
    assert d0 > 0.49

    c_u_inv = IV(1.0) / (IV(24.0) * u_lo_iv)
    rem_k1_Gp = float((IV(a1 * abs(GAMMAS[0])) * (IV(0.5 * (a1 + 1.0)) + c_u_inv * delta_iv)
                       * iv_pow_const(delta_iv, 1.0 - a1)).hi)
    rem_kge2_Gp = 0.0
    for k in range(1, K):
        ak = ALPHAS[k]
        pw_diff = max(0.0, (ak - 1.0) - (2.0 * a1 - 1.0))
        term = float((IV(ak * abs(GAMMAS[k])) * (IV(1.0) if pw_diff == 0.0 else iv_pow_const(delta_iv, pw_diff))).hi)
        rem_kge2_Gp = up(rem_kge2_Gp + term)
    rem_sin_Gp = float((g_n2_sum * iv_pow_const(delta_iv, 2.0 - 2.0 * a1)).hi)
    C_Gp = up(up(rem_k1_Gp + rem_kge2_Gp) + rem_sin_Gp)

    eps0 = float((SQRT3 * IV(a1) / IV(a1 + 1.0) * c1 - IV(a1) * g1 * c_pa1).abs_max())
    D0 = float((IV(1.5 * B1) / IV(d0)).hi)
    lead_c = float((SQRT3 * IV(a1) / IV(a1 + 1.0) * IV(float(c1.abs_max()))).hi)
    D1 = float((((IV(1.0) + IV(1.0) / IV(2.0 * a1 + 1.0)) * IV(B2) + IV(lead_c) * IV(M_I)) / IV(d0)
                + IV(0.1) * iv_pow_const(delta_iv, 2.0 - 2.0 * a1) + IV(C_Gp)).hi)
    l2_tip = float((IV(eps0) * iv_sqrt(iv_pow_const(delta_iv, 2.0 * a1 - 1.0) / IV(2.0 * a1 - 1.0))
                    + IV(D0) * iv_sqrt(delta_iv)
                    + IV(D1) * iv_sqrt(iv_pow_const(delta_iv, 4.0 * a1 - 1.0) / IV(4.0 * a1 - 1.0))).hi)

    # --------------------------------------------------------------------------
    # Step 2B: Rigorous Simpson integration + degree-4 Taylor residual on [delta, pi]
    # --------------------------------------------------------------------------
    geom_e = np.geomspace(delta, 0.4, 3600 + 1)
    unif_e = np.linspace(0.4, float(PI.lo), 3500 + 1)[1:]
    edges = np.concatenate([geom_e, unif_e])
    N_p = len(edges) - 1
    a_arr = edges[:-1]
    b_arr = edges[1:]
    m_arr = 0.5 * (a_arr + b_arr)
    h_iv = IV(b_arr) - IV(a_arr)
    w_iv = h_iv * IV(0.5)
    T_iv = IV(a_arr, b_arr)

    ds_a, _, _, _, dth_a = eval_ds_and_Gp(IV(a_arr))
    ds_b, _, _, _, dth_b = eval_ds_and_Gp(IV(b_arr))
    ds_m, Gp_m, sh_m, ch_m, dth_m = eval_ds_and_Gp(IV(m_arr))
    ds_T, Gp_T, sh_T, ch_T, dth_T = eval_ds_and_Gp(T_iv)

    h2 = h_iv.sqr()
    h5 = h2.sqr() * h_iv
    simpson_err = (h5 / IV(120.0)) * ds_T.c[4]
    panel_dI = (h_iv / IV(6.0)) * (ds_a.c[0] + IV(4.0) * ds_m.c[0] + ds_b.c[0]) - simpson_err

    w2 = w_iv.sqr()
    w3 = w2 * w_iv
    w4 = w2.sqr()
    w5 = w4 * w_iv
    half_dI = (ds_m.c[0] * w_iv
               - ds_m.c[1] * (w2 * IV(0.5))
               + ds_m.c[2] * (w3 * INV3)
               - ds_m.c[3] * (w4 * IV(0.25))
               + ds_T.c[4] * (w5 * IV(0.2)))

    dI_left_lo = np.empty(N_p, dtype=np.float64)
    dI_left_hi = np.empty(N_p, dtype=np.float64)
    cur_lo, cur_hi = float(dI_delta.lo), float(dI_delta.hi)
    for j in range(N_p):
        dI_left_lo[j] = cur_lo
        dI_left_hi[j] = cur_hi
        cur_lo = dn(cur_lo + panel_dI.lo[j])
        cur_hi = up(cur_hi + panel_dI.hi[j])
    dI_left = IV(dI_left_lo, dI_left_hi)
    dI_end = IV(cur_lo, cur_hi)

    dI_m_val = dI_left + half_dI
    dt_box = IV(-w_iv.hi, w_iv.hi)
    dI_T_val = dI_m_val + ds_T.c[0] * dt_box

    dI_m_jet = Jet4(dI_m_val, ds_m.c[0], ds_m.c[1] * IV(0.5), ds_m.c[2] * INV3, ds_m.c[3] * IV(0.25))
    dI_T_jet = Jet4(dI_T_val, ds_T.c[0], ds_T.c[1] * IV(0.5), ds_T.c[2] * INV3, ds_T.c[3] * IV(0.25))

    rp_m = eval_rp_jet(IV(m_arr), ds_m, dI_m_jet, Gp_m, sh_m, ch_m)
    rp_T = eval_rp_jet(T_iv, ds_T, dI_T_jet, Gp_T, sh_T, ch_T)

    rp_enc = (rp_m.c[0]
              + rp_m.c[1] * dt_box
              + rp_m.c[2] * IV(np.zeros_like(w2.lo), w2.hi)
              + rp_m.c[3] * IV(-w3.hi, w3.hi)
              + rp_T.c[4] * IV(np.zeros_like(w4.lo), w4.hi))

    max_rp_pan = rp_enc.abs_max()
    pan_sq_hi = up(h_iv.hi * up(max_rp_pan * max_rp_pan))
    sum_sq_hi = 0.0
    for val in pan_sq_hi:
        sum_sq_hi = up(sum_sq_hi + val)

    sliver_w = up(float(PI.hi) - float(PI.lo))
    T_sliv = IV(np.array([float(PI.lo)]), np.array([float(PI.hi)]))
    ds_sl, Gp_sl, sh_sl, ch_sl, dth_sl = eval_ds_and_Gp(T_sliv)
    dI_sl_val = dI_end + ds_sl.c[0] * IV(0.0, sliver_w)
    dI_sl_jet = Jet4(dI_sl_val, ds_sl.c[0], ds_sl.c[1] * IV(0.5), ds_sl.c[2] * INV3, ds_sl.c[3] * IV(0.25))
    rp_sl = eval_rp_jet(T_sliv, ds_sl, dI_sl_jet, Gp_sl, sh_sl, ch_sl)
    max_rp_sl = float(rp_sl.c[0].abs_max()[0])
    sum_sq_hi = up(sum_sq_hi + up(sliver_w * up(max_rp_sl * max_rp_sl)))

    l2_main = up(math.sqrt(sum_sq_hi))
    l2_total = up(l2_tip + l2_main)
    res_inf = float((INV3 * iv_sqrt(PI * INV3) * IV(l2_total)).hi)

    ds_sl0 = IV(float(ds_sl.c[0].lo[0]), float(ds_sl.c[0].hi[0]))
    I_bar_pi = PI * IV(0.5) + dI_end + ds_sl0 * IV(0.0, sliver_w)

    print(f"[Step 2] ||r'||_L2 <= {l2_total:.3e} => ||T(th_bar)-th_bar||_inf <= {res_inf:.3e} ({time.time()-t0_start:.2f}s)",
          file=sys.stderr)

    # --------------------------------------------------------------------------
    # Step 3: Rigorous contraction bound ||DT(theta_bar)||_inf <= q0 < 1
    # --------------------------------------------------------------------------
    t_c0 = time.time()
    th_enc = (dth_m.c[0] + PI6) + dth_T.c[1] * dt_box
    assert float(np.min(th_enc.lo)) >= -1e-4 and float(np.max(th_enc.hi)) <= 1.0
    I_T = T_iv * IV(0.5) + dI_T_val
    I_over_t_lo = float(np.min((I_T / T_iv).lo))
    c_I = min(d0, I_over_t_lo, float((I_bar_pi / PI).lo))
    assert c_I > 0.22

    cos_th_T = iv_cos(th_enc)
    J_T = I_T / sh_T.c[0]
    Jp_clean = (rp_enc + Gp_T.c[0]) * J_T

    J_tip_hi = float(((IV(1.0) + IV(2.0 * M_I) * iv_pow_const(delta_iv, a1)) / u_lo_iv).hi)
    J_tip_lo = float((IV(1.0) - IV(2.0 * M_I) * iv_pow_const(delta_iv, a1)).lo)
    CJ_tip = float(((IV(abs(a1 * GAMMAS[0]) * float(c_pa1.abs_max()) + eps0)
                     + IV(D0) * iv_pow_const(delta_iv, 1.0 - a1)
                     + IV(D1 + C_Gp) * iv_pow_const(delta_iv, a1)) * IV(J_tip_hi)).hi)
    CJ_main = float(np.max((Jp_clean.abs_iv() * iv_pow_const(T_iv, 1.0 - a1)).hi))
    C_J = max(CJ_tip, CJ_main)

    # Step 3A: Cap (0, s0], s0 = 0.03
    s0 = 0.03
    s0_iv = IV(s0)
    sig0 = iv_sin(s0_iv * IV(0.5))
    a0 = iv_cos(s0_iv * IV(0.5))
    Mx = 15.0
    u_star_max = 0.46
    assert float(iv_sin(IV(0.5 * u_star_max)).lo) > float((IV(Mx) * sig0).hi)
    b_star = iv_cos(IV(0.5 * u_star_max))

    mask_s0 = a_arr < s0
    J_s0_min = min(J_tip_lo, float(np.min(J_T.lo[mask_s0])))
    mask_us = a_arr < u_star_max
    th_us_min = min(float((PI6 - IV(M_th) * iv_pow_const(delta_iv, a1)).lo), float(np.min(th_enc.lo[mask_us])))
    assert th_us_min > 0.0
    cos_th_us_max = float(iv_cos(IV(th_us_min)).hi)

    I_g_exact = IV(4.0) * iv_log(SQRT2 + IV(1.0))
    sig0_sq = sig0.sqr()
    termB = (sig0_sq / (IV(1.0) + a0)) * (
        IV(Mx) * (-iv_log(sig0_sq)) + IV(2.0) * (IV(Mx) * iv_log(IV(Mx)) - IV(Mx) + IV(2.0))
    )
    termC = IV(2.0 * Mx) * (IV(1.0) - a0) * (IV(1.0) / (a0 + b_star) + LN2)
    t0_small_p1 = (IV(2.0) / (IV(3.0) * PI * IV(J_s0_min))) * (IV(cos_th_us_max) / b_star) * (I_g_exact + termB + termC)
    t0_small_p2 = (IV(2.0) / (IV(3.0) * PI * IV(J_s0_min))) * iv_log(IV(Mx + 1.0) / IV(Mx - 1.0))
    term0_small = float((t0_small_p1 + t0_small_p2).hi)

    mask_half = a_arr < float(PI.hi * 0.5)
    M_WI_half = max(1.0 / d0, float(np.max((T_iv / I_T).hi[mask_half])))
    int_xa = (LN2
              + IV(a1) * iv_log(IV(5.0) / IV(2.0))
              + (IV(16.0) / IV(15.0)) * iv_pow_const(IV(4.0), a1 - 1.0) / IV(1.0 - a1))
    c_sin_half = float((iv_sin(IV(0.81)) / IV(0.81)).lo)
    assert float((PI * IV(0.5) + s0_iv).hi) * 0.5 <= 0.81
    tR_small_p1 = (IV(M_WI_half) / (IV(3.0) * PI * IV(J_s0_min))
                   * (IV(2.0) / IV(c_sin_half).sqr()) * (IV(C_J) / IV(a1))
                   * iv_pow_const(s0_iv, a1) * int_xa)
    J_min_all = float(np.min(J_T.lo))
    tR_small_p2 = (IV(1.0) / (IV(3.0) * PI * IV(J_s0_min))
                   * (s0_iv / a0) * IV(up(J_tip_hi - J_min_all)) * (IV(1.0) / IV(c_I)) * (PI * IV(0.5)))
    termR_small = float((tR_small_p1 + tR_small_p2).hi)
    q_small = up(term0_small + termR_small)
    print(f"[Step 3A] Cap (0, {s0}]: term0 <= {term0_small:.5f}, termR <= {termR_small:.5f} => q_small <= {q_small:.5f}",
          file=sys.stderr)

    # Step 3B: Main region [s0, pi]
    s_geom = np.geomspace(s0, 0.5, 90 + 1)
    s_unif = np.linspace(0.5, float(PI.hi), 200 + 1)[1:]
    s_grid = np.concatenate([s_geom, s_unif])
    Ns = len(s_grid) - 1
    S_lo, S_hi = s_grid[:-1], s_grid[1:]
    S_iv = IV(S_lo, S_hi)

    u_g1 = np.geomspace(1e-4, 0.03, 35 + 1)
    u_g2 = np.geomspace(0.03, 0.5, 110 + 1)[1:]
    u_un = np.linspace(0.5, float(PI.hi), 320 + 1)[1:]
    u_grid = np.concatenate([[0.0], u_g1, u_g2, u_un])
    Nu = len(u_grid) - 1
    U_lo, U_hi = u_grid[:-1], u_grid[1:]
    U_iv = IV(U_lo, U_hi)
    U_len = IV(U_hi) - IV(U_lo)

    def map_to_coarse(c_lo, c_hi):
        n_c = len(c_lo)
        I_c_lo = np.empty(n_c); I_c_hi = np.empty(n_c)
        J_c_lo = np.empty(n_c); J_c_hi = np.empty(n_c)
        Jp_c_lo = np.empty(n_c); Jp_c_hi = np.empty(n_c)
        ct_c_hi = np.empty(n_c)
        WI_hi = np.empty(n_c)
        i0 = np.searchsorted(b_arr, c_lo, side="right")
        i1 = np.searchsorted(a_arr, c_hi, side="left")
        for k in range(n_c):
            lo_idx = max(0, i0[k] - 1)
            hi_idx = min(N_p, i1[k] + 1)
            sl = slice(lo_idx, hi_idx)
            I_c_lo[k] = np.min(I_T.lo[sl])
            I_c_hi[k] = np.max(I_T.hi[sl])
            J_c_lo[k] = np.min(J_T.lo[sl])
            J_c_hi[k] = np.max(J_T.hi[sl])
            Jp_c_lo[k] = np.min(Jp_clean.lo[sl])
            Jp_c_hi[k] = np.max(Jp_clean.hi[sl])
            ct_c_hi[k] = np.max(cos_th_T.hi[sl])
            WI_hi[k] = np.max((T_iv / I_T).hi[sl])
            if c_lo[k] <= delta:
                I_c_lo[k] = 0.0
                J_c_lo[k] = min(J_c_lo[k], J_tip_lo)
                J_c_hi[k] = max(J_c_hi[k], J_tip_hi)
                ct_c_hi[k] = max(ct_c_hi[k], cos_th_us_max)
                WI_hi[k] = max(WI_hi[k], 1.0 / d0)
            if c_hi[k] >= float(PI.lo):
                I_c_lo[k] = min(I_c_lo[k], float(I_bar_pi.lo))
                I_c_hi[k] = max(I_c_hi[k], float(I_bar_pi.hi))
                J_c_lo[k] = min(J_c_lo[k], float(I_bar_pi.lo))
                J_c_hi[k] = max(J_c_hi[k], float((I_bar_pi / iv_sin(IV(float(PI.lo) * 0.5))).hi))
                Jp_c_lo[k] = min(Jp_c_lo[k], float(Jp_clean.lo[-1]))
                Jp_c_hi[k] = max(Jp_c_hi[k], 0.0)
                ct_c_hi[k] = 1.0
                WI_hi[k] = max(WI_hi[k], float((PI / I_bar_pi).hi))
        return IV(I_c_lo, I_c_hi), IV(J_c_lo, J_c_hi), IV(Jp_c_lo, Jp_c_hi), ct_c_hi, WI_hi

    I_S, J_S, Jp_S, _, _ = map_to_coarse(S_lo, S_hi)
    I_U, J_U, Jp_U, ct_U_hi, WI_U_hi = map_to_coarse(U_lo, U_hi)

    W_U_hi = np.empty(Nu)
    w_acc = 0.0
    for j in range(Nu):
        w_acc = up(w_acc + up(U_len.hi[j] * ct_U_hi[j]))
        W_U_hi[j] = w_acc
    WI_tight_hi = np.where(I_U.lo > 0.0, np.minimum(up(W_U_hi / np.where(I_U.lo > 0.0, I_U.lo, 1.0)), WI_U_hi), WI_U_hi)

    a_S = iv_cos(S_iv * IV(0.5))
    sig_S = iv_sin(S_iv * IV(0.5))
    sin_S = iv_sin(S_iv)
    cos_S = iv_cos(S_iv)
    b_U = iv_cos(U_iv * IV(0.5))
    sig_U = iv_sin(U_iv * IV(0.5))
    cos_U = iv_cos(U_iv)
    sig_S_sq = sig_S.sqr()
    sig_U_sq = sig_U.sqr()

    def _int_ln_pos(d_lo, d_hi, ce):
        t_hi = IV(d_hi) * (iv_log(IV(ce) / IV(d_hi)) + IV(1.0)) if d_hi > 0.0 else IV(0.0)
        t_lo = IV(d_lo) * (iv_log(IV(ce) / IV(d_lo)) + IV(1.0)) if d_lo > 0.0 else IV(0.0)
        return float((t_hi - t_lo).hi)

    max_q_main = 0.0
    for i in range(Ns):
        si_lo, si_hi = float(S_lo[i]), float(S_hi[i])
        ai = IV(float(a_S.lo[i]), float(a_S.hi[i]))
        sigi = IV(float(sig_S.lo[i]), float(sig_S.hi[i]))
        sigi2 = IV(float(sig_S_sq.lo[i]), float(sig_S_sq.hi[i]))
        sini = IV(float(sin_S.lo[i]), float(sin_S.hi[i]))
        cosi = IV(float(cos_S.lo[i]), float(cos_S.hi[i]))
        Ii = IV(float(I_S.lo[i]), float(I_S.hi[i]))
        Ji = IV(float(J_S.lo[i]), float(J_S.hi[i]))

        pad = max(2.5 * (si_hi - si_lo), 1e-4)
        sep_left = (np.arange(Nu) >= 1) & (U_hi < si_lo - pad)
        sep_right = U_lo > si_hi + pad
        diag = (np.arange(Nu) >= 1) & (~sep_left) & (~sep_right)

        t0_arr = np.zeros(Nu)
        tR_arr = np.zeros(Nu)

        # Tip j = 0: [0, 1e-4]
        u1_iv = IV(float(U_hi[0]))
        b0 = IV(float(b_U.lo[0]), float(b_U.hi[0]))
        sig0_u2 = IV(float(sig_U_sq.lo[0]), float(sig_U_sq.hi[0]))
        int_ln_tip = float((IV(2.0) * ai * u1_iv * (iv_log(IV(2.0) * sigi / u1_iv) + IV(1.0))).hi)
        rem_tip_iv = (IV(-1e-6, 0.0)
                      - iv_log(IV(1.0) - sig0_u2 / sigi2)
                      + (ai - IV(1.0)) * iv_log(sigi2)
                      + IV(2.0) * iv_log(ai + b0) - IV(2.0) * ai * iv_log(IV(1.0) + b0))
        t0_arr[0] = up(up(int_ln_tip + up(U_len.hi[0] * float(rem_tip_iv.abs_max()))) * ct_U_hi[0])
        tR_arr[0] = up(U_len.hi[0] * float((sini / (cosi - IV(float(cos_U.lo[0]), float(cos_U.hi[0]))).abs_iv()
                                            * ((Ji - IV(float(J_U.lo[0]), float(J_U.hi[0]))).abs_iv() / Ji)).hi)
                       * WI_tight_hi[0])

        # sep_left (dependency-free)
        if np.any(sep_left):
            idx = np.where(sep_left)[0]
            bj = IV(b_U.lo[idx], b_U.hi[idx])
            s2j = IV(sig_U_sq.lo[idx], sig_U_sq.hi[idx])
            k0_l = (-iv_log(sigi2 / s2j - IV(1.0))
                    - (IV(1.0) - ai) * iv_log(s2j)
                    + IV(2.0) * iv_log(IV(1.0) - (IV(1.0) - ai) / (IV(1.0) + bj))
                    + IV(2.0) * (IV(1.0) - ai) * iv_log(IV(1.0) + bj))
            t0_arr[idx] = up(U_len.hi[idx] * up(k0_l.abs_max() * ct_U_hi[idx]))
            cosj = IV(cos_U.lo[idx], cos_U.hi[idx])
            Jj = IV(J_U.lo[idx], J_U.hi[idx])
            r_l = (sini / (cosi - cosj).abs_iv()) * ((Ji - Jj).abs_iv() / Ji)
            tR_arr[idx] = up(U_len.hi[idx] * up(r_l.hi * WI_tight_hi[idx]))

        # sep_right (dependency-free + exact near-pi bound)
        if np.any(sep_right):
            idx = np.where(sep_right)[0]
            reg = b_U.lo[idx] > 0.05
            if np.any(reg):
                ir = idx[reg]
                br = IV(b_U.lo[ir], b_U.hi[ir])
                s2r = IV(sig_U_sq.lo[ir], sig_U_sq.hi[ir])
                k0_r = (-iv_log(IV(1.0) - sigi2 / s2r)
                        - (IV(1.0) - ai) * iv_log(s2r)
                        + IV(2.0) * iv_log(IV(1.0) - (IV(1.0) - ai) / (IV(1.0) + br))
                        + IV(2.0) * (IV(1.0) - ai) * iv_log(IV(1.0) + br))
                t0_arr[ir] = up(U_len.hi[ir] * up(k0_r.abs_max() * ct_U_hi[ir]))
            if np.any(~reg):
                ip = idx[~reg]
                bp = IV(b_U.lo[ip], b_U.hi[ip])
                s2p = IV(sig_U_sq.lo[ip], sig_U_sq.hi[ip])
                k0_p = (IV(2.0) * sigi2 * ai * bp) / (s2p - sigi2)
                t0_arr[ip] = up(U_len.hi[ip] * up(k0_p.hi * ct_U_hi[ip]))
            cosj = IV(cos_U.lo[idx], cos_U.hi[idx])
            Jj = IV(J_U.lo[idx], J_U.hi[idx])
            r_r = (sini / (cosi - cosj).abs_iv()) * ((Ji - Jj).abs_iv() / Ji)
            tR_arr[idx] = up(U_len.hi[idx] * up(r_r.hi * WI_tight_hi[idx]))

        # diag (near/overlapping S_i)
        for j in np.where(diag)[0]:
            uj_lo, uj_hi = float(U_lo[j]), float(U_hi[j])
            du = float(U_len.hi[j])
            bj = IV(float(b_U.lo[j]), float(b_U.hi[j]))
            s2j = IV(float(sig_U_sq.lo[j]), float(sig_U_sq.hi[j]))
            if si_lo > float(PI.lo) - 0.12:
                max_diff = max(abs(si_hi - uj_lo), abs(uj_hi - si_lo))
                assert max_diff <= 0.15
                c_den = float((IV(2.0) * iv_sin(IV(0.25 * (si_lo + uj_lo)))
                               * iv_sin(IV(0.25 * max_diff)) / IV(max_diff)).lo)
                c_num = float(((ai + bj) / IV(c_den)).hi)
                c_eff = max(c_num, max_diff)
                int_log_term = up(2.0 * _int_ln_pos(0.0, 0.5 * du, c_eff))
                rem_b = float((ai * iv_log((IV(1.0) + bj) / (IV(1.0) - bj))).abs_max())
                t0_arr[j] = up(up(int_log_term + up(du * rem_b)) * ct_U_hi[j])
            else:
                H_sum = IV(si_lo + uj_lo, si_hi + uj_hi) * IV(0.5)
                max_diff = max(abs(si_hi - uj_lo), abs(uj_hi - si_lo))
                sinc_iv = IV(float((iv_sin(IV(0.5 * max_diff)) / IV(0.5 * max_diff)).lo), 1.0)
                ratio_iv = (IV(2.0) * s2j) / (iv_sin(H_sum) * sinc_iv)
                c_sc = float(0.5 * (ratio_iv.lo + ratio_iv.hi))
                smooth_d = (iv_log(ratio_iv / IV(c_sc))
                            - (IV(1.0) - ai) * iv_log(s2j)
                            + IV(2.0) * iv_log(IV(1.0) - (IV(1.0) - ai) / (IV(1.0) + bj))
                            + IV(2.0) * (IV(1.0) - ai) * iv_log(IV(1.0) + bj))
                c_eff = max(c_sc, max_diff)
                if uj_hi <= si_lo:
                    int_log = _int_ln_pos(si_lo - uj_hi, si_lo - uj_lo, c_eff)
                elif uj_lo >= si_hi:
                    int_log = _int_ln_pos(uj_lo - si_hi, uj_hi - si_hi, c_eff)
                else:
                    s_best = min(max(0.5 * (uj_lo + uj_hi), si_lo), si_hi)
                    int_log = up(_int_ln_pos(0.0, s_best - uj_lo, c_eff) + _int_ln_pos(0.0, uj_hi - s_best, c_eff))
                extra_c = float(iv_log(IV(c_sc) / IV(c_eff)).abs_max())
                t0_arr[j] = up(up(int_log + up(du * up(float(smooth_d.abs_max()) + extra_c))) * ct_U_hi[j])

            h_lo = min(si_lo, uj_lo)
            h_hi = max(si_hi, uj_hi)
            Jp_H_max = max(abs(float(Jp_S.lo[i])), abs(float(Jp_S.hi[i])),
                           abs(float(Jp_U.lo[j])), abs(float(Jp_U.hi[j])))
            if h_hi < float(PI.lo) - 0.05:
                sin_H_lo = float(iv_sin(IV(h_lo, h_hi)).lo)
                val_R = float((sini / IV(sin_H_lo) * IV(Jp_H_max) / Ji).hi) * WI_tight_hi[j]
            else:
                val_R = float(((PI.sqr() * IV(0.5)) * IV(Jp_H_max) / Ji).hi) * WI_tight_hi[j]
            tR_arr[j] = up(du * val_R)

        t0_sum = 0.0
        tR_sum = 0.0
        for val in t0_arr:
            t0_sum = up(t0_sum + val)
        for val in tR_arr:
            tR_sum = up(tR_sum + val)

        term0_i = float((IV(t0_sum) / (IV(3.0) * PI * Ii)).hi)
        termR_i = float((IV(tR_sum) / (IV(3.0) * PI)).hi)
        q_i = up(term0_i + termR_i)
        if q_i > max_q_main:
            max_q_main = q_i

    q0 = max(q_small, max_q_main)
    assert q0 < 0.95
    print(f"[Step 3B] Main [{s0}, pi] ({Ns}x{Nu}, {time.time()-t_c0:.2f}s): ||DT(th_bar)||_inf <= {q0:.5f} < 1",
          file=sys.stderr)

    # --------------------------------------------------------------------------
    # Step 4: Lipschitz bound, Banach Fixed-Point Theorem, and Positivity
    # --------------------------------------------------------------------------
    rho = up(2.0 * res_inf / dn(1.0 - q0))
    c_Ip = dn(c_I - rho)
    assert c_Ip > 0.2
    cI_iv = IV(c_I)
    cIp_iv = IV(c_Ip)
    A_lip = float((IV(1.0) / cI_iv + IV(1.0) / (cI_iv * cIp_iv) + IV(2.0) / cI_iv.sqr()
                   + IV(1.0) / (cIp_iv * cI_iv.sqr()) + IV(1.0) / (cIp_iv.sqr() * cI_iv)).hi)
    q_ball = up(q0 + up(A_lip * rho))
    assert q_ball < 1.0
    r_star = up(res_inf / dn(1.0 - q_ball))
    assert r_star <= rho

    # A posteriori positivity theta*(s) > 0 on (0, pi)
    mask_pos = b_arr <= float(PI.lo) - 1e-2
    th_pos_min = min(float((PI6 - IV(M_th) * iv_pow_const(delta_iv, a1)).lo), float(np.min(th_enc.lo[mask_pos])))
    assert th_pos_min > 1000.0 * r_star
    mask_end = b_arr > float(PI.lo) - 1e-2
    c_pi_lo = min(-float(np.max(dth_T.c[1].hi[mask_end])), -float(dth_sl.c[1].hi[0]))
    assert c_pi_lo > 0.1
    assert float(np.min(I_T.lo[mask_end])) - up(r_star * float(PI.hi)) > 0.7
    mask_mid = (a_arr >= 0.78) & (b_arr <= 1.57)
    sin_th_mid_lo = float(np.min(iv_sin(th_enc + IV(-r_star, r_star)).lo[mask_mid]))
    pos_slope = float((IV(0.25) * PI * IV(0.41) * IV(sin_th_mid_lo)
                       / (IV(3.0) * PI * (I_bar_pi + IV(r_star) * PI))).lo)
    neg_slope = float(((IV(r_star) / IV(0.7)) * (PI.sqr() * IV(0.5)) / (IV(3.0) * PI)).hi)
    assert pos_slope > 1000.0 * neg_slope
    print(f"[Step 4] Banach contraction: q_ball <= {q_ball:.6f} < 1, ||theta*-theta_bar||_inf <= {r_star:.3e}, theta* > 0 certified",
          file=sys.stderr)

    # --------------------------------------------------------------------------
    # Step 5: Rigorous enclosure of s_ext = H / lambda
    # --------------------------------------------------------------------------
    r_iv = IV(-r_star, r_star)
    I_star_pi = I_bar_pi + r_iv * PI
    num_HL = IV(3.0) * iv_pow_iv(I_star_pi, IV(2.0) * INV3)

    dth_tip_rad = float((IV(M_th) * iv_pow_const(delta_iv, a1) + IV(r_star)).hi)
    dI_tip_rad = float((IV(M_I) * iv_pow_const(delta_iv, a1) + IV(r_star)).hi)
    th_tip_iv = PI6 + IV(-dth_tip_rad, dth_tip_rad)
    I_over_s_tip = IV(0.5) + IV(-dI_tip_rad, dI_tip_rad)
    den_tip = (iv_cos(th_tip_iv) / iv_pow_iv(I_over_s_tip, INV3)) * (IV(1.5) * iv_pow_iv(delta_iv, IV(2.0) * INV3))

    def eval_den_bar_jet(x_iv, dth_j, dI_j):
        t = Jet4.var(x_iv)
        I_j = t * IV(0.5) + dI_j
        _, c_th = jet_sin_cos(dth_j + PI6)
        return c_th * jet_pow_iv(I_j, -INV3)

    dI_right_lo = np.empty(N_p); dI_right_hi = np.empty(N_p)
    dI_right_lo[:-1] = dI_left_lo[1:]; dI_right_hi[:-1] = dI_left_hi[1:]
    dI_right_lo[-1] = float(dI_end.lo); dI_right_hi[-1] = float(dI_end.hi)
    dI_right = IV(dI_right_lo, dI_right_hi)

    f_a = iv_cos(dth_a.c[0] + PI6) / iv_pow_iv(IV(a_arr) * IV(0.5) + dI_left, INV3)
    f_m = iv_cos(dth_m.c[0] + PI6) / iv_pow_iv(IV(m_arr) * IV(0.5) + dI_m_val, INV3)
    f_b = iv_cos(dth_b.c[0] + PI6) / iv_pow_iv(IV(b_arr) * IV(0.5) + dI_right, INV3)
    f_T_jet = eval_den_bar_jet(T_iv, dth_T, dI_T_jet)
    panel_den_bar = (h_iv / IV(6.0)) * (f_a + IV(4.0) * f_m + f_b) - (h5 / IV(120.0)) * f_T_jet.c[4]

    I_min_T = I_T - IV(r_star) * T_iv
    assert np.all(I_min_T.lo > 0.0)
    pert_dens = IV(r_star) * (iv_pow_iv(I_min_T, -INV3) + INV3 * T_iv * iv_pow_iv(I_min_T, IV(-4.0) * INV3))
    panel_den_pert = (h_iv * pert_dens).hi

    den_main_lo = 0.0
    den_main_hi = 0.0
    for j in range(N_p):
        den_main_lo = dn(den_main_lo + dn(panel_den_bar.lo[j] - panel_den_pert[j]))
        den_main_hi = up(den_main_hi + up(panel_den_bar.hi[j] + panel_den_pert[j]))

    den_sliv = IV(0.0, float((IV(sliver_w) / iv_pow_iv(I_star_pi, INV3)).hi))
    den_total = den_tip + IV(den_main_lo, den_main_hi) + den_sliv
    s_ext = num_HL / (IV(4.0) * den_total)

    # Convert to clean exact outward-rounded rationals (denominator 10^11)
    lo_f = Fraction(float(s_ext.lo))
    hi_f = Fraction(float(s_ext.hi))
    scale = 10 ** 11
    a_rat = Fraction(math.floor(lo_f * scale), scale)
    b_rat = Fraction(math.ceil(hi_f * scale), scale)
    assert a_rat <= lo_f and hi_f <= b_rat
    width = float(b_rat - a_rat)
    assert width < 1e-8

    print(f"[Step 5] Certified s_ext in [{float(a_rat):.12f}, {float(b_rat):.12f}], width = {width:.3e} ({time.time()-t0_start:.2f}s)",
          file=sys.stderr)
    print(json.dumps({"interval": [f"{a_rat.numerator}/{a_rat.denominator}", f"{b_rat.numerator}/{b_rat.denominator}"]}))


if __name__ == "__main__":
    main()
