import OMAStatements.S_mo_376074
open OMA.S_mo_376074
open MeasureTheory Set
open scoped BigOperators

lemma mo376074_scaling (t : ℝ) :
    (∫ y in (0 : ℝ)..t, Real.exp (-y^2)) =
      t * ∫ x in Icc (0 : ℝ) 1, Real.exp (-(t*x)^2) := by
  by_cases ht : t = 0
  · simp [ht]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun y : ℝ => Real.exp (-y^2)) ht
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, h,
    ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

lemma mo376074_radial (n : ℕ) (t : ℝ) :
    let C : Set (Fin n → ℝ) := univ.pi (fun _ => Icc 0 1)
    let R : (Fin n → ℝ) → ℝ := fun x => Real.sqrt (∑ i, (x i)^2)
    (∫ r in Icc 0 (Real.sqrt n), Real.exp (-t^2 * r^2) ∂Measure.map R (volume.restrict C)) =
      (∫ x in Icc (0 : ℝ) 1, Real.exp (-(t*x)^2)) ^ n := by
  classical
  intro C R
  let D := Icc (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict D
  let F : ℝ → ℝ := fun r => Real.exp (-t^2 * r^2)
  let f : ℝ → ℝ := fun x => Real.exp (-(t*x)^2)
  have hC : MeasurableSet C :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)
  have hR : Measurable R := by
    change Measurable (fun x : Fin n → ℝ => Real.sqrt (∑ i, (x i)^2))
    fun_prop
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hbound : ∀ x ∈ C, R x ∈ Icc (0 : ℝ) (Real.sqrt n) := by
    intro x hx
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
    calc
      (∑ i, (x i)^2) ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : x i ∈ D := hx i (mem_univ i)
        nlinarith [hi.1, hi.2, mul_nonneg hi.1 (sub_nonneg.mpr hi.2)]
      _ = (n : ℝ) := by simp
  have hmap : (Measure.map R (volume.restrict C)).restrict (Icc 0 (Real.sqrt n)) =
      Measure.map R (volume.restrict C) := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff hR.aemeasurable measurableSet_Icc).2
    filter_upwards [ae_restrict_mem hC] with x hx using hbound x hx
  have hpi : Measure.pi (fun _ : Fin n => μ) = volume.restrict C := by
    apply Measure.pi_eq
    intro s hs
    have hinter : (univ.pi s) ∩ C = univ.pi (fun i => s i ∩ D) := by
      ext x
      simp only [C, D, mem_inter_iff, mem_univ_pi]
      exact forall_and.symm
    rw [Measure.restrict_apply (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i)),
      hinter, volume_pi, Measure.pi_pi]
    simp only [μ, Measure.restrict_apply (hs _)]
  have hexp (x : Fin n → ℝ) : F (R x) = ∏ i, f (x i) := by
    have hnonneg : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
    dsimp [F, R, f]
    rw [Real.sq_sqrt hnonneg, ← Real.exp_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∫ r, F r ∂(Measure.map R (volume.restrict C)).restrict (Icc 0 (Real.sqrt n))) =
    (∫ x, f x ∂μ)^n
  rw [hmap, integral_map hR.aemeasurable hF.aestronglyMeasurable, ← hpi]
  simp_rw [hexp]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => f)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_376074.main := by
  intro n hn t
  dsimp only
  rw [mo376074_radial n t, mo376074_scaling t]
  constructor
  · exact mul_pow _ _ _
  · congr 1
    let a := ∫ x in Icc (0 : ℝ) 1, Real.exp (-(t*x)^2)
    have ha : 0 ≤ a := integral_nonneg (fun x => (Real.exp_pos _).le)
    change a = (a ^ n) ^ (1 / (n : ℝ))
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have he : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    rw [← Real.rpow_natCast_mul ha n (1 / (n : ℝ)), he, Real.rpow_one]
