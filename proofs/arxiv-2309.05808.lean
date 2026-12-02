import OMAStatements.S_arxiv_2309_05808
import Mathlib

namespace OMA.Sol2309
open OMA.S_arxiv_2309_05808

theorem core (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (i j k : ℕ)
    (h : 2 ≤ j + k) : |a^i*b^j*c^k| ≤ b^2+c^2 := by
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have h1 : |a|^i ≤ 1 := pow_le_one₀ (abs_nonneg _) ha
  have hb2 : b^2 = |b|^2 := (sq_abs b).symm
  have hc2 : c^2 = |c|^2 := (sq_abs c).symm
  have pb := abs_nonneg b
  have pc := abs_nonneg c
  have qa : 0 ≤ |a|^i := pow_nonneg (abs_nonneg _) _
  have qb : 0 ≤ |b|^j := pow_nonneg pb _
  have qc : 0 ≤ |c|^k := pow_nonneg pc _
  have key : |b|^j*|c|^k ≤ b^2+c^2 := by
    rcases Nat.lt_or_ge j 2 with hj | hj
    · rcases Nat.lt_or_ge k 2 with hk | hk
      · have : j = 1 := by omega
        have : k = 1 := by omega
        subst j; subst k
        nlinarith [sq_nonneg (|b| - |c|)]
      · have e1 : |c|^k ≤ |c|^2 := pow_le_pow_of_le_one pc hc hk
        have e2 : |b|^j ≤ 1 := pow_le_one₀ pb hb
        nlinarith [sq_nonneg b, mul_le_mul e2 e1 qc zero_le_one]
    · have e1 : |b|^j ≤ |b|^2 := pow_le_pow_of_le_one pb hb hj
      have e2 : |c|^k ≤ 1 := pow_le_one₀ pc hc
      nlinarith [sq_nonneg c, mul_le_mul e1 e2 qc (sq_nonneg _)]
  calc |a|^i*|b|^j*|c|^k = |a|^i*(|b|^j*|c|^k) := by ring
    _ ≤ 1*(b^2+c^2) := mul_le_mul h1 key (mul_nonneg qb qc) zero_le_one
    _ = b^2+c^2 := one_mul _

theorem monoX (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (i j k : ℕ)
    (h : 2 ≤ j + k) : |x^i*y^j*z^k| ≤ y^2+z^2 := core x y z hx hy hz i j k h

theorem monoY (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (i j k : ℕ)
    (h : 2 ≤ i + k) : |x^i*y^j*z^k| ≤ x^2+z^2 := by
  have := core y x z hy hx hz j i k h
  rwa [show y^j*x^i*z^k = x^i*y^j*z^k by ring] at this

theorem monoZ (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (i j k : ℕ)
    (h : 2 ≤ i + j) : |x^i*y^j*z^k| ≤ x^2+y^2 := by
  have := core z x y hz hx hy k i j h
  rwa [show z^k*x^i*y^j = x^i*y^j*z^k by ring] at this

theorem casex (x y z : ℝ) (hs : x^2+y^2+z^2 = 1) (hb : 1/3 ≤ x^2)
    (h1 : traceDerivative 1 2 3 x y z y (-x) 0 = 0)
    (h2 : traceDerivative 1 2 3 x y z z 0 (-x) = 0) : y^2+z^2 = 0 := by
  have hx : |x| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y, sq_nonneg z]
  have hy : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg x, sq_nonneg z]
  have hz : |z| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y, sq_nonneg x]
  simp only [traceDerivative, traceCorrection, traceTerm, harmonicCubic, cubicD, perturbationSize] at h1 h2
  have key : 8*x^2*y^2 + 16*x^2*z^2 ≤ (1/10000)*6528*(y^2+z^2) := by
    linarith [mul_eq_zero_of_right (x*y) h1, mul_eq_zero_of_right (x*z) h2,
      (abs_le.mp (monoX x y z hx hy hz 1 2 4 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 1 2 4 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 1 2 6 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 1 2 6 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 1 4 2 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 1 4 2 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 1 4 4 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 1 4 4 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 2 1 4 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 2 1 4 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 2 2 3 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 2 2 3 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 2 3 2 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 2 3 2 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 2 4 1 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 2 4 1 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 2 4 3 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 2 4 3 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 2 5 0 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 2 5 0 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 2 6 1 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 2 6 1 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 3 0 4 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 3 0 4 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 3 0 6 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 3 0 6 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 3 2 2 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 3 2 2 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 3 2 4 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 3 2 4 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 4 1 2 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 4 1 2 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 4 1 4 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 4 1 4 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 4 2 1 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 4 2 1 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 4 3 0 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 4 3 0 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 4 3 2 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 4 3 2 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 4 4 1 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 4 4 1 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 4 5 0 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 4 5 0 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 5 0 2 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 5 0 2 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 5 0 4 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 5 0 4 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 6 1 2 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 6 1 2 (by norm_num))).2, 
      (abs_le.mp (monoX x y z hx hy hz 6 3 0 (by norm_num))).1, 
      (abs_le.mp (monoX x y z hx hy hz 6 3 0 (by norm_num))).2]
  have h0 : 0 ≤ y^2+z^2 := by positivity
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y), mul_nonneg (sq_nonneg x) (sq_nonneg z)]

theorem casey (x y z : ℝ) (hs : x^2+y^2+z^2 = 1) (hb : 1/3 ≤ y^2)
    (h1 : traceDerivative 1 2 3 x y z (-y) x 0 = 0)
    (h2 : traceDerivative 1 2 3 x y z 0 z (-y) = 0) : x^2+z^2 = 0 := by
  have hx : |x| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y, sq_nonneg z]
  have hy : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg x, sq_nonneg z]
  have hz : |z| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y, sq_nonneg x]
  simp only [traceDerivative, traceCorrection, traceTerm, harmonicCubic, cubicD, perturbationSize] at h1 h2
  have key : 8*y^2*x^2 + 8*y^2*z^2 ≤ (1/10000)*4620*(x^2+z^2) := by
    linarith [mul_eq_zero_of_right (y*x) h1, mul_eq_zero_of_right (y*z) h2,
      (abs_le.mp (monoY x y z hx hy hz 0 2 5 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 0 2 5 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 0 4 3 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 0 4 3 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 0 4 5 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 0 4 5 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 0 6 3 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 0 6 3 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 1 2 4 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 1 2 4 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 1 2 6 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 1 2 6 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 1 4 2 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 1 4 2 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 1 4 4 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 1 4 4 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 2 1 4 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 2 1 4 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 2 2 3 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 2 2 3 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 2 3 2 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 2 3 2 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 2 4 1 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 2 4 1 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 2 4 3 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 2 4 3 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 2 5 0 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 2 5 0 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 2 6 1 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 2 6 1 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 3 2 2 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 3 2 2 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 3 2 4 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 3 2 4 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 4 1 2 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 4 1 2 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 4 1 4 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 4 1 4 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 4 2 1 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 4 2 1 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 4 3 0 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 4 3 0 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 4 3 2 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 4 3 2 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 4 4 1 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 4 4 1 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 4 5 0 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 4 5 0 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 6 1 2 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 6 1 2 (by norm_num))).2, 
      (abs_le.mp (monoY x y z hx hy hz 6 3 0 (by norm_num))).1, 
      (abs_le.mp (monoY x y z hx hy hz 6 3 0 (by norm_num))).2]
  have h0 : 0 ≤ x^2+z^2 := by positivity
  nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg x), mul_nonneg (sq_nonneg y) (sq_nonneg z)]

theorem casez (x y z : ℝ) (hs : x^2+y^2+z^2 = 1) (hb : 1/3 ≤ z^2)
    (h1 : traceDerivative 1 2 3 x y z (-z) 0 x = 0)
    (h2 : traceDerivative 1 2 3 x y z 0 (-z) y = 0) : x^2+y^2 = 0 := by
  have hx : |x| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y, sq_nonneg z]
  have hy : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg x, sq_nonneg z]
  have hz : |z| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y, sq_nonneg x]
  simp only [traceDerivative, traceCorrection, traceTerm, harmonicCubic, cubicD, perturbationSize] at h1 h2
  have key : 16*z^2*x^2 + 8*z^2*y^2 ≤ (1/10000)*6528*(x^2+y^2) := by
    linarith [mul_eq_zero_of_right (z*x) h1, mul_eq_zero_of_right (z*y) h2,
      (abs_le.mp (monoZ x y z hx hy hz 0 2 5 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 0 2 5 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 0 4 3 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 0 4 3 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 0 4 5 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 0 4 5 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 0 6 3 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 0 6 3 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 1 2 4 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 1 2 4 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 1 2 6 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 1 2 6 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 1 4 2 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 1 4 2 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 1 4 4 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 1 4 4 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 2 1 4 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 2 1 4 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 2 2 3 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 2 2 3 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 2 3 2 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 2 3 2 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 2 4 1 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 2 4 1 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 2 4 3 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 2 4 3 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 2 6 1 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 2 6 1 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 3 0 4 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 3 0 4 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 3 0 6 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 3 0 6 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 3 2 2 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 3 2 2 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 3 2 4 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 3 2 4 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 4 1 2 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 4 1 2 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 4 1 4 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 4 1 4 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 4 2 1 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 4 2 1 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 4 3 2 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 4 3 2 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 4 4 1 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 4 4 1 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 5 0 2 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 5 0 2 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 5 0 4 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 5 0 4 (by norm_num))).2, 
      (abs_le.mp (monoZ x y z hx hy hz 6 1 2 (by norm_num))).1, 
      (abs_le.mp (monoZ x y z hx hy hz 6 1 2 (by norm_num))).2]
  have h0 : 0 ≤ x^2+y^2 := by positivity
  nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg x), mul_nonneg (sq_nonneg z) (sq_nonneg y)]

theorem notvan (x y z : ℝ) (hs : x^2+y^2+z^2 = 1) : ¬ vanishingShapeDerivative 1 2 3 x y z := by
  intro H
  have hsq : 1/3 ≤ x^2 ∨ 1/3 ≤ y^2 ∨ 1/3 ≤ z^2 := by
    by_contra hc
    have h1 : ¬ 1/3 ≤ x^2 := fun h => hc (Or.inl h)
    have h2 : ¬ 1/3 ≤ y^2 := fun h => hc (Or.inr (Or.inl h))
    have h3 : ¬ 1/3 ≤ z^2 := fun h => hc (Or.inr (Or.inr h))
    linarith [not_le.mp h1, not_le.mp h2, not_le.mp h3]
  rcases hsq with hb | hb | hb
  · have e := casex x y z hs hb (H _ _ _ (by ring)).1 (H _ _ _ (by ring)).1
    have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    subst hy hz
    have c := (H 0 1 0 (by ring)).2 (by norm_num)
    simp only [cubicDerivative, radiusTerm, harmonicCubic, cubicD, cubicDD, perturbationSize] at c
    nlinarith [sq_nonneg x]
  · have e := casey x y z hs hb (H _ _ _ (by ring)).1 (H _ _ _ (by ring)).1
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    subst hx hz
    have c := (H 0 0 1 (by ring)).2 (by norm_num)
    simp only [cubicDerivative, radiusTerm, harmonicCubic, cubicD, cubicDD, perturbationSize] at c
    nlinarith [sq_nonneg y]
  · have e := casez x y z hs hb (H _ _ _ (by ring)).1 (H _ _ _ (by ring)).1
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx hy
    have c := (H 1 0 0 (by ring)).2 (by norm_num)
    simp only [cubicDerivative, radiusTerm, harmonicCubic, cubicD, cubicDD, perturbationSize] at c
    nlinarith [sq_nonneg z]

end OMA.Sol2309

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_05808.main) := by
  rintro ⟨r, hr, h⟩
  have : Nonempty OMA.S_arxiv_2309_05808.UnitSphere :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hr.continuousOn
  obtain ⟨s, t, A, B, C, D, hs, ht, hpr, himp⟩ := h p hp
  have q1 := hpr 1 0
  have q2 := hpr 0 1
  have q3 := hpr 1 1
  have q4 := hpr 1 (-1)
  have hB : B = 0 := by
    have : s * B = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hC : C = 0 := by
    have : t * C = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  subst hB hC
  have hA : t * A = 0 := by linarith
  have hA' : A = 0 := by
    rcases mul_eq_zero.mp hA with h | h
    · linarith
    · exact h
  subst hA'
  have hD : D = 0 := by
    have : s * D = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hv := himp ⟨rfl, rfl, rfl, hD⟩
  have hn : ‖(p : OMA.S_arxiv_2309_05808.E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  exact OMA.Sol2309.notvan _ _ _ hn hv
