import OMAStatements.S_mo_279281

open OMA.S_mo_279281
open MeasureTheory Set

private lemma gaussianIntegrable :
    Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by
  convert integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num) using 1
  ext u
  congr 1
  ring

private lemma gaussianStep (x y : ℝ) (hxy : x < y) :
    (∫ u in Iic x, Real.exp (-(u ^ 2) / 2)) <
      ∫ u in Iic y, Real.exp (-(u ^ 2) / 2) := by
  let f : ℝ → ℝ := fun u => Real.exp (-(u ^ 2) / 2)
  change (∫ u in Iic x, f u) < ∫ u in Iic y, f u
  have hc : Continuous f := by fun_prop
  have hp : 0 < ∫ u in x..y, f u := by
    exact intervalIntegral.integral_pos hxy hc.continuousOn (fun u _ => (Real.exp_pos _).le)
      ⟨x, ⟨le_rfl, hxy.le⟩, Real.exp_pos _⟩
  rw [intervalIntegral.integral_of_le hxy.le] at hp
  have hd : Disjoint (Iic x) (Ioc x y) :=
    Set.disjoint_left.mpr (fun u hu hv => not_lt_of_ge hu hv.1)
  have he : Iic x ∪ Ioc x y = Iic y := by
    ext u
    simp only [mem_union, mem_Iic, mem_Ioc]
    constructor
    · rintro (hu | hu)
      · exact hu.trans hxy.le
      · exact hu.2
    · intro hu
      by_cases h : u ≤ x
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_not_ge h, hu⟩
  rw [← he, setIntegral_union hd measurableSet_Ioc gaussianIntegrable.integrableOn
    gaussianIntegrable.integrableOn]
  linarith

private lemma PhiStrict : StrictMono Phi := by
  intro x y hxy
  unfold Phi
  exact mul_lt_mul_of_pos_left (gaussianStep x y hxy)
    (inv_pos.mpr (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)))

private lemma negativeExample (x : ℝ) : g 1 (-1) x < 0 := by
  unfold g
  rw [one_mul, sub_neg]
  exact PhiStrict (by linarith : -x + (-1) < -x)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279281.main) := by
  intro h
  obtain ⟨x, y, hxy, hx, hy⟩ :=
    (h 1 (-1) (by norm_num) (by norm_num)).2.2 (negativeExample _)
  exact (ne_of_lt (negativeExample x)) hx
