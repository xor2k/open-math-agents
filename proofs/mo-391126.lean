import OMAStatements.S_mo_391126

namespace MO391126

open Filter Real Set
open scoped Topology

private noncomputable def F (a x : ℝ) : ℝ :=
  x ^ 2 * sin (a * x⁻¹)

private noncomputable def f (a x : ℝ) : ℝ :=
  if x = 0 then 0 else 2 * x * sin (a * x⁻¹) - a * cos (a * x⁻¹)

private lemma hasDerivAt_F (a x : ℝ) : HasDerivAt (F a) (f a x) x := by
  by_cases hx : x = 0
  · subst x
    simp only [f, if_true]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ => |t|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hzero : F a 0 = 0 := by simp [F]
      have hs : t⁻¹ * t ^ 2 = t := by field_simp
      simp only [zero_add, hzero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      unfold F
      rw [← mul_assoc, hs, abs_mul]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (abs_sin_le_one (a * t⁻¹)) (abs_nonneg t)
    · simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  · rw [f, if_neg hx]
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    have hd := hp.mul ((hasDerivAt_inv hx).const_mul a).sin
    refine hd.congr_deriv ?_
    field_simp
    ring

private lemma abs_mul_sin_inv_le_one (x : ℝ) : |x * sin x⁻¹| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · calc
      |x * sin x⁻¹| = |x| * |sin x⁻¹| := abs_mul _ _
      _ ≤ |x| * |x⁻¹| := mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg x)
      _ = 1 := by rw [abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hx)]

private lemma f_one_lower (x : ℝ) : -3 ≤ f 1 x := by
  by_cases hx : x = 0
  · norm_num [hx, f]
  · have hs := (abs_le.mp (abs_mul_sin_inv_le_one x)).1
    have hc := cos_le_one x⁻¹
    simp only [f, if_neg hx, one_mul]
    linarith

private lemma abs_F_one_le (x : ℝ) : |F 1 x| ≤ |x| := by
  calc
    |F 1 x| = |x| * |x * sin x⁻¹| := by rw [← abs_mul]; simp [F, pow_two, mul_assoc]
    _ ≤ |x| := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (abs_mul_sin_inv_le_one x) (abs_nonneg x)

/-- Adding a double-frequency derivative cancels the oscillatory term in the square
and leaves a positive gap to the right of zero. -/
private lemma no_square_primitive :
    ¬ ∃ H : ℝ → ℝ, ∀ x, HasDerivAt H (f 1 x ^ 2) x := by
  rintro ⟨H, hH⟩
  let q : ℝ → ℝ := fun x => f 1 x ^ 2 + (1 / 4) * f 2 x
  have hq (x : ℝ) : HasDerivAt (fun y => H y + (1 / 4) * F 2 y) (q x) x :=
    (hH x).add ((hasDerivAt_F 2 x).const_mul (1 / 4))
  have hnear {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 32) : 1 / 4 < q x := by
    have hsc : sin x⁻¹ * cos x⁻¹ ≤ 1 := calc
      sin x⁻¹ * cos x⁻¹ ≤ |sin x⁻¹ * cos x⁻¹| := le_abs_self _
      _ = |sin x⁻¹| * |cos x⁻¹| := abs_mul _ _
      _ ≤ 1 := by
        simpa only [one_mul] using
          mul_le_mul (abs_sin_le_one (x⁻¹)) (abs_cos_le_one (x⁻¹))
            (abs_nonneg (cos x⁻¹)) zero_le_one
    have hcross := mul_le_mul_of_nonneg_left hsc (show 0 ≤ 4 * x by positivity)
    have hdouble := mul_le_mul_of_nonneg_left (neg_one_le_sin (2 * x⁻¹))
      (show 0 ≤ x / 2 by positivity)
    calc
      1 / 4 < 1 / 2 + (2 * x * sin x⁻¹) ^ 2 -
          (4 * x) * (sin x⁻¹ * cos x⁻¹) + (x / 2) * sin (2 * x⁻¹) := by
        linarith [sq_nonneg (2 * x * sin x⁻¹)]
      _ = q x := by
        simp only [q, f, if_neg hx.ne', one_mul, cos_two_mul]
        ring
  obtain ⟨c, hc, heq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt (f' := q)
    (a := 0) (b := 1 / 32) (by norm_num)
    (fun x _ => (hq x).hasDerivWithinAt)
    (show q 0 < 1 / 4 by norm_num [q, f])
    (hnear (by norm_num) le_rfl)
  exact (ne_of_gt (hnear hc.1 hc.2.le)) heq

private theorem derivative_loses_primitive : ∃ (p P : ℝ → ℝ) (h : ℝ ≃ₜ ℝ),
    (∀ x, HasDerivAt P (p x) x) ∧ ¬ ∃ G : ℝ → ℝ, ∀ x, HasDerivAt G (p (h x)) x := by
  let k : ℝ → ℝ := fun x => 4 * x + F 1 x
  have hk (x : ℝ) : HasDerivAt k (4 + f 1 x) x :=
    (hasDerivAt_const_mul 4).add (hasDerivAt_F 1 x)
  have hm : StrictMono k := strictMono_of_hasDerivAt_pos hk fun x => by
    linarith [f_one_lower x]
  -- adapted from `surjective_psiFun` in proofs/mo-372345.lean
  have hsurj : Function.Surjective k := by
    intro y
    have hc : Continuous k := continuous_iff_continuousAt.mpr fun x => (hk x).continuousAt
    have hy : y ∈ Icc (k (-|y|)) (k |y|) := by
      constructor
      · have hb := (abs_le.mp (abs_F_one_le (-|y|))).2
        rw [abs_neg, abs_abs] at hb
        dsimp [k]
        linarith [neg_abs_le y, abs_nonneg y]
      · have hb := (abs_le.mp (abs_F_one_le |y|)).1
        rw [abs_abs] at hb
        dsimp [k]
        linarith [le_abs_self y, abs_nonneg y]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (a := -|y|) (b := |y|)
      (by linarith [abs_nonneg y]) hc.continuousOn hy
    exact ⟨x, hx⟩
  -- adapted from `psiHomeo` in proofs/mo-372345.lean
  let e : ℝ ≃ₜ ℝ := (hm.orderIsoOfSurjective k hsurj).toHomeomorph
  have he (x : ℝ) : e.symm (k x) = x := e.symm_apply_apply x
  refine ⟨f 1, F 1, e.symm, hasDerivAt_F 1, ?_⟩
  rintro ⟨G, hG⟩
  -- The chain rule would give an antiderivative of the square of the oscillating derivative.
  apply no_square_primitive
  refine ⟨fun x => G (k x) - 4 * F 1 x, fun x => ?_⟩
  have hcomp := (hG (k x)).comp x (hk x)
  rw [he] at hcomp
  exact (hcomp.sub ((hasDerivAt_F 1 x).const_mul 4)).congr_deriv (by ring)

end MO391126

theorem OMA.solution : type_of% @OMA.S_mo_391126.main := MO391126.derivative_loses_primitive
