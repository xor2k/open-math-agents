import OMAStatements.S_mo_125374

open Finset OMA.S_mo_125374
open scoped BigOperators

/-- For the local Hermite interpolation suggested by timur on MathOverflow 125374,
the energy on a unit interval is obtained from a polynomial antiderivative,
using the fundamental theorem of calculus as in `proofs/mo-121148.lean`. -/
private theorem integral_accel_sq (s a b : ℝ) :
    (∫ x in (0 : ℝ)..1, (accel s (s - a / 2) (s + b / 2) x)^2) =
      (a^2 + b^2) / 2 + (b - a)^2 / 2 := by
  let A := 2 * a - b
  let B := 3 * (b - a)
  let F : ℝ → ℝ := fun x => A^2 * x + A * B * x^2 + (B^2 / 3) * x^3
  have hDeriv (x : ℝ) :
      HasDerivAt F ((accel s (s - a / 2) (s + b / 2) x)^2) x := by
    convert! ((hasDerivAt_const_mul (x := x) (A^2)).add
      ((hasDerivAt_pow 2 x).const_mul (A * B))).add
      ((hasDerivAt_pow 3 x).const_mul (B^2 / 3)) using 1
    norm_num [A, B, accel]
    ring
  have hCont : Continuous (fun x => (accel s (s - a / 2) (s + b / 2) x)^2) := by
    unfold accel
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x)
    (hCont.intervalIntegrable 0 1)]
  dsimp [F, A, B]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_125374.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s l r
    unfold hermite hermiteSlope
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro s l r u
    constructor
    · unfold hermite hermiteSlope
      convert! ((hasDerivAt_const_mul (x := u) l).add
        ((hasDerivAt_pow 2 u).const_mul (3 * s - 2 * l - r))).add
        ((hasDerivAt_pow 3 u).const_mul (l + r - 2 * s)) using 1
      norm_num
      ring
    · unfold hermiteSlope accel
      convert! ((hasDerivAt_const_mul (x := u) (2 * (3 * s - 2 * l - r))).const_add l).add
        ((hasDerivAt_pow 2 u).const_mul (3 * (l + r - 2 * s))) using 1
      norm_num
      ring
  · intro n s d h0 hn
    have hshift : (∑ i ∈ range n, (d (i + 1))^2) = ∑ i ∈ range n, (d i)^2 := by
      apply sub_eq_zero.mp
      rw [← sum_sub_distrib, sum_range_sub (fun i => (d i)^2), hn, h0, sub_self]
    simp_rw [integral_accel_sq, add_div, sum_add_distrib, ← sum_div, hshift]
    ring
  · intro a b c
    have gap (t : ℝ) : localEnergy a b c t - localEnergy a b c 0 =
        2 * (a - 2 * b + c) * t + 6 * t^2 := by
      unfold localEnergy
      ring
    constructor
    · intro h
      have hmin := sub_nonneg.mpr (h (-(a - 2 * b + c) / 6))
      rw [gap] at hmin
      have hsq : (a - 2 * b + c)^2 ≤ 0 := by nlinarith only [hmin]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    · intro h t
      apply sub_nonneg.mp
      rw [gap, h, mul_zero, zero_mul, zero_add]
      exact mul_nonneg (by norm_num) (sq_nonneg t)
