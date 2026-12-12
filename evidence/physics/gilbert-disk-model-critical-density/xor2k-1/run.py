#!/usr/bin/env python3
"""Certified rational upper bound for the critical density of the planar Gilbert disk model.

Proves lambda_c <= 33499/10000 = 3.3499 (improving the 3.372 rigorous upper bound)
combined with Kong and Yeh's (2007) rigorous lower bound lambda_c >= 4/(3*sqrt(3)) > 3849/5000,
giving the certified enclosure lambda_c in [3849/5000, 33499/10000].

All arithmetic uses exact Python fractions.Fraction outward-rounded interval arithmetic
with zero floating-point operations in the verification path.
"""

from fractions import Fraction
import json
import math


class IV:
    """Exact rational outward-rounded interval [lo, hi] using fractions.Fraction."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo = Fraction(lo)
        self.hi = Fraction(hi)
        if self.lo > self.hi:
            raise ValueError(f"Invalid empty interval [{self.lo}, {self.hi}]")

    def __add__(self, other):
        other = other if isinstance(other, IV) else IV(other)
        return IV(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        other = other if isinstance(other, IV) else IV(other)
        return IV(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __mul__(self, other):
        other = other if isinstance(other, IV) else IV(other)
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return IV(min(prods), max(prods))

    def sqr(self):
        if self.lo >= 0:
            return IV(self.lo * self.lo, self.hi * self.hi)
        if self.hi <= 0:
            return IV(self.hi * self.hi, self.lo * self.lo)
        return IV(Fraction(0), max(self.lo * self.lo, self.hi * self.hi))


def sqrt_frac_iv(x: Fraction, bits: int = 128) -> IV:
    """Rigorous rational enclosure [lo, hi] of sqrt(x) for x >= 0, checked by lo^2 <= x <= hi^2."""
    if x < 0:
        raise ValueError("sqrt of negative rational")
    if x == 0:
        return IV(0, 0)
    scale = 1 << bits
    q = (x.numerator * scale * scale) // x.denominator
    r = math.isqrt(q)
    lo = Fraction(r, scale)
    hi = Fraction(r + 2, scale)
    while lo * lo > x:
        lo -= Fraction(1, scale)
    while hi * hi < x:
        hi += Fraction(1, scale)
    assert lo >= 0 and lo * lo <= x <= hi * hi
    return IV(lo, hi)


def iv_sqrt(a: IV, bits: int = 128) -> IV:
    assert a.lo >= 0
    return IV(sqrt_frac_iv(a.lo, bits).lo, sqrt_frac_iv(a.hi, bits).hi)


def iv_exp_neg(a: IV, n_terms: int = 28) -> IV:
    """Rigorous enclosure of exp(-x) for x in [a.lo, a.hi] >= 0.

    Uses monotonicity of exp(-x) = 1 / exp(x) and exact Taylor series for exp(x) >= 0:
      exp(x) = sum_{k=0}^{N-1} x^k/k! + R_N,  0 <= R_N <= (x^N / N!) / (1 - x/(N+1))
    valid for 0 <= x < N + 1.
    """
    assert a.lo >= 0

    def exp_pos_iv(x: Fraction) -> IV:
        assert 0 <= x < n_terms
        s = Fraction(0)
        term = Fraction(1)
        for k in range(n_terms):
            s += term
            term = term * x / (k + 1)
        rem_hi = term / (Fraction(1) - x / (n_terms + 1))
        return IV(s, s + rem_hi)

    e_lo = exp_pos_iv(a.lo)
    e_hi = exp_pos_iv(a.hi)
    return IV(Fraction(1) / e_hi.hi, Fraction(1) / e_lo.lo)


def iv_circular_segment_factor(c: IV, n_terms: int = 24) -> IV:
    """Rigorous enclosure of f(c) = 2*arcsin(c) - sin(2*arcsin(c)) = 2*arcsin(c) - 2*c*sqrt(1-c^2).

    Since f'(c) = 4*c^2 / sqrt(1 - c^2) = 4 * sum_{k=0}^inf (2k)! / ((k!)^2 4^k) c^{2k+2} >= 0,
    f is strictly increasing on [0, 1) and has the strictly positive Taylor series
      f(c) = 4 * sum_{k=0}^inf ((2k)! / ((k!)^2 4^k (2k+3))) * c^{2k+3}.
    Because the binomial coefficients (2k)!/((k!)^2 4^k) are decreasing and 1/(2k+3) is
    decreasing, the tail after N terms is bounded above by tail_N / (1 - c^2).
    """
    assert c.lo >= 0 and c.hi < Fraction(1, 2)

    def f_pt(x: Fraction) -> IV:
        s = Fraction(0)
        coeff = Fraction(1)
        x2 = x * x
        xpow = x * x2
        for k in range(n_terms):
            s += Fraction(4) * coeff * xpow / (2 * k + 3)
            coeff = coeff * (2 * k + 1) / (2 * k + 2)
            xpow *= x2
        rem_hi = Fraction(4) * coeff * xpow / (2 * n_terms + 3) / (Fraction(1) - x2)
        return IV(s, s + rem_hi)

    return IV(f_pt(c.lo).lo, f_pt(c.hi).hi)


def cap_area_iv(vx: IV, vy: IV, ax: IV, ay: IV, bx: IV, by: IV) -> IV:
    """Exact enclosure of Area(triangle(V, A, B)) - Area(circular segment of radius 1/2 on chord AB)."""
    cross = (ax - vx) * (by - vy) - (ay - vy) * (bx - vx)
    assert cross.lo > 0 or cross.hi < 0
    tri = (cross if cross.lo > 0 else -cross) * IV(Fraction(1, 2))
    c2 = (ax - bx).sqr() + (ay - by).sqr()
    c = iv_sqrt(c2)
    # Circular segment of radius r = 1/2 with chord c has angle theta = 2*arcsin(c/(2r)) = 2*arcsin(c)
    # and area (r^2 / 2) * (theta - sin(theta)) = (1/8) * f(c).
    seg = iv_circular_segment_factor(c) * IV(Fraction(1, 8))
    area = tri - seg
    assert area.lo > 0
    return area


def verify():
    # Lower endpoint: Kong & Yeh (2007) prove lambda_c >= 4/(3*sqrt(3)).
    # Verify exact integer inequality (3849/5000)^2 < (4/(3*sqrt(3)))^2 = 16/27.
    low = Fraction(3849, 5000)
    assert low * low < Fraction(16, 27)

    # Upper endpoint: certified disjoint-hexagon site percolation coupling on the triangular lattice.
    r_hex = Fraction(2861, 10000)
    lam = Fraction(33499, 10000)

    # Geometric hypothesis checks (exact rational inequalities):
    # (H1) Internal clique: diam(H_R) = 2*R <= 1 and radius R <= 1.
    assert 2 * r_hex <= 1
    # (H2a) Opposite edge midpoint M_3 is strictly inside B(M_0, 1/2): (2a)^2 = 3*R^2 < 1/4.
    assert 3 * r_hex * r_hex < Fraction(1, 4)
    # (H2b) All four non-opposite vertices lie strictly inside B(M_0, 1/2): (7/4)*R^2 < 1/4.
    assert Fraction(7, 4) * r_hex * r_hex < Fraction(1, 4)
    # (H2c) The two opposite vertices V_3, V_4 lie strictly outside B(M_0, 1/2): (13/4)*R^2 > 1/4.
    assert Fraction(13, 4) * r_hex * r_hex > Fraction(1, 4)

    sqrt3 = sqrt_frac_iv(Fraction(3))
    apothem = sqrt3 * IV(r_hex / 2)
    area_hex = sqrt3 * IV(Fraction(3, 2) * r_hex * r_hex)

    # Coordinates in frame with M_0 = (0, -a), V_3 = (R/2, +a), M_5 = (-3R/4, -a/2):
    v3x, v3y = IV(r_hex / 2), apothem
    m0x, m0y = IV(0), -apothem
    m5x, m5y = IV(-Fraction(3, 4) * r_hex), -apothem * IV(Fraction(1, 2))

    # P_1 = (x_1, a): intersection of partial B(M_0, 1/2) with top edge y = a (x > 0).
    x1 = sqrt_frac_iv(Fraction(1, 4) - 3 * r_hex * r_hex)
    assert x1.lo > 0 and x1.hi < r_hex / 2
    p1x, p1y = x1, apothem

    # P_2 = V_3 + t_2*(1/2, -sqrt(3)/2): intersection of partial B(M_0, 1/2) with edge V_3 V_2.
    # Solves t^2 - (5/2)R*t + (13/4)R^2 - 1/4 = 0, smallest root t_2 = (5R - sqrt(4 - 27R^2)) / 4.
    disc_t2 = Fraction(4) - 27 * r_hex * r_hex
    assert disc_t2 > 0
    t2 = (IV(5 * r_hex) - sqrt_frac_iv(disc_t2)) * IV(Fraction(1, 4))
    # (H2d) t_2 in (0, R/2) guarantees P_2 lies strictly in the vertex-V_3 Voronoi quadrilateral W_3.
    assert t2.lo > 0 and t2.hi < r_hex / 2
    p2x = IV(r_hex / 2) + t2 * IV(Fraction(1, 2))
    p2y = apothem - t2 * sqrt3 * IV(Fraction(1, 2))

    # Check circle equations ||P_1 - M_0||^2 = 1/4 and ||P_2 - M_0||^2 = 1/4 contain 1/4.
    d2_p1_m0 = (p1x - m0x).sqr() + (p1y - m0y).sqr()
    d2_p2_m0 = (p2x - m0x).sqr() + (p2y - m0y).sqr()
    assert d2_p1_m0.lo <= Fraction(1, 4) <= d2_p1_m0.hi
    assert d2_p2_m0.lo <= Fraction(1, 4) <= d2_p2_m0.hi

    # B_1 = Area(H_R \ B(M_0, 1/2)) = 2 * Area(corner cap at V_3).
    k0 = cap_area_iv(v3x, v3y, p1x, p1y, p2x, p2y)
    b1 = k0 * IV(2)

    # Q = rho_Q * (1/2, sqrt(3)/2): intersection of partial B(M_0, 1/2) and partial B(M_5, 1/2)
    # on the radial symmetry axis O-V_3. Solves rho^2 + (3/2)R*rho + (3/4)R^2 - 1/4 = 0.
    rho_q = (sqrt_frac_iv(Fraction(4) - 3 * r_hex * r_hex) - IV(3 * r_hex)) * IV(Fraction(1, 4))
    assert rho_q.lo > 0 and rho_q.hi < r_hex
    qx = rho_q * IV(Fraction(1, 2))
    qy = rho_q * sqrt3 * IV(Fraction(1, 2))

    d2_q_m0 = (qx - m0x).sqr() + (qy - m0y).sqr()
    d2_q_m5 = (qx - m5x).sqr() + (qy - m5y).sqr()
    assert d2_q_m0.lo <= Fraction(1, 4) <= d2_q_m0.hi
    assert d2_q_m5.lo <= Fraction(1, 4) <= d2_q_m5.hi

    # Verify P_2 lies strictly outside B(M_5, 1/2) and P_1 lies strictly inside B(M_5, 1/2),
    # so B_2 = Area(H_R \ (B(M_0, 1/2) U B(M_5, 1/2))) = 2 * Area(cap(V_3, P_2, Q)).
    assert ((p2x - m5x).sqr() + (p2y - m5y).sqr()).lo > Fraction(1, 4)
    assert ((p1x - m5x).sqr() + (p1y - m5y).sqr()).hi < Fraction(1, 4)
    b2 = cap_area_iv(v3x, v3y, p2x, p2y, qx, qy) * IV(2)

    # Verify disjointness of area decomposition inside H_R:
    assert (area_hex - b1).lo > 0
    assert (area_hex - b2).lo > 0
    assert (b1 - b2 * IV(2)).lo > 0

    # Exact inclusion-exclusion probability P_lambda(E(H_R)):
    #   P_lambda(E(H_R)) = 1 - 6*exp(-lam*(A - B_1)) + 6*exp(-lam*(A - B_2)) - exp(-lam*A).
    p_open = (
        IV(1)
        - iv_exp_neg(IV(lam) * (area_hex - b1)) * IV(6)
        + iv_exp_neg(IV(lam) * (area_hex - b2)) * IV(6)
        - iv_exp_neg(IV(lam) * area_hex)
    )

    # Certified supercriticality for i.i.d. site percolation on the triangular lattice (p_c = 1/2):
    assert p_open.lo > Fraction(1, 2), f"Expected P(E) > 1/2, got lower bound {p_open.lo}"

    return [f"{low.numerator}/{low.denominator}", f"{lam.numerator}/{lam.denominator}"]


if __name__ == "__main__":
    interval = verify()
    print(json.dumps({"interval": interval}))
