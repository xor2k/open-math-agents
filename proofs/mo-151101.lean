import OMAStatements.S_mo_151101

open MeasureTheory
open scoped Pointwise

namespace OMA.P_mo_151101

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma rhs_nonneg (A B R : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    0 ≤ A + B * R - A * (B * R) / (8 * (A + B * R)) := by
  have hBR : 0 ≤ B * R := mul_nonneg hB hR
  rcases eq_or_lt_of_le (add_nonneg hA hBR) with h | h
  · rw [← h]; simp
  · have : A * (B * R) / (8 * (A + B * R)) ≤ A + B * R := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hA hBR]
    linarith

end OMA.P_mo_151101

open OMA.P_mo_151101 in
theorem OMA.solution : type_of% @OMA.S_mo_151101.main := by
  intro C hCc hCv h0 hvol R hR hRC a b f hf0 hfi hf1
  set A := max a 0 with hAdef
  set B := max b 0 with hBdef
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have haA : a ≤ A := le_max_left _ _
  have hbB : b ≤ B := le_max_left _ _
  have hCm : MeasurableSet C := hCc.isClosed.measurableSet
  have hvolC : volume.real C = 1 := by simp [Measure.real, hvol]
  have hfin : volume C < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  -- general reduction
  suffices key : ∀ g : Plane → ℝ, IntegrableOn g C →
      (∀ x ∈ C, 0 ≤ f x → a * Real.sqrt (f x) + b * ‖x‖ * f x ≤ g x) →
      (∫ x in C, g x) ≤ A + B * R - A * (B * R) / (8 * (A + B * R)) →
      (∫ x in C, a * Real.sqrt (f x) + b * ‖x‖ * f x) ≤
        A + B * R - A * (B * R) / (8 * (A + B * R)) by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · -- A = 0
      apply key (fun x => B * R * f x) (hfi.const_mul _)
      · intro x hx hfx
        have h1 : a * Real.sqrt (f x) ≤ 0 := by
          have : a ≤ 0 := by linarith
          exact mul_nonpos_of_nonpos_of_nonneg this (Real.sqrt_nonneg _)
        have h2 : b * ‖x‖ * f x ≤ B * R * f x := by
          apply mul_le_mul_of_nonneg_right _ hfx
          calc b * ‖x‖ ≤ B * ‖x‖ := mul_le_mul_of_nonneg_right hbB (norm_nonneg _)
            _ ≤ B * R := mul_le_mul_of_nonneg_left (hRC x hx) hB
        linarith
      · rw [integral_const_mul, hf1, ← hA0]; simp
    · -- A > 0
      have hBR : 0 ≤ B * R := mul_nonneg hB hR
      have hP : 0 < A + B * R := by linarith
      set H : Set Plane := (1 / 2 : ℝ) • C with hHdef
      have hHC : H ⊆ C := by
        rintro _ ⟨y, hy, rfl⟩
        exact hCv.smul_mem_of_zero_mem h0 hy ⟨by norm_num, by norm_num⟩
      have hHm : MeasurableSet H := (hCc.smul (1 / 2 : ℝ)).isClosed.measurableSet
      have hHnorm : ∀ x ∈ H, ‖x‖ ≤ R / 2 := by
        rintro _ ⟨y, hy, rfl⟩
        rw [norm_smul]
        have := hRC y hy
        simp only [one_div, norm_inv, Real.norm_ofNat]
        linarith
      have hHvol : volume H = 1 / 4 := by
        rw [hHdef, Measure.addHaar_smul, hvol, finrank_euclideanSpace_fin]
        rw [show |((1 : ℝ) / 2) ^ 2| = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
      set δ : ℝ := A * (B * R) / (2 * (A + B * R)) with hδ
      set M : ℝ := A / 2 + B * R with hM
      apply key (fun x => M * f x + A / 2 - H.indicator (fun _ => δ) x)
      · refine ((hfi.const_mul M).add ?_).sub ?_
        · exact integrableOn_const hfin.ne
        · exact (integrableOn_const hfin.ne).indicator hHm
      · intro x hx hfx
        set s := Real.sqrt (f x) with hs
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have hfs : f x = s ^ 2 := (Real.sq_sqrt hfx).symm
        have h1 : a * s ≤ A * s := mul_le_mul_of_nonneg_right haA hs0
        have h2 : b * ‖x‖ * f x ≤ B * ‖x‖ * f x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbB (norm_nonneg _)) hfx
        have hxR := hRC x hx
        by_cases hxH : x ∈ H
        · rw [Set.indicator_of_mem hxH]
          have hxR2 := hHnorm x hxH
          have h3 : B * ‖x‖ ≤ B * (R / 2) := mul_le_mul_of_nonneg_left hxR2 hB
          have h4 : A * s ≤ (A + B * R) / 2 * s ^ 2 + A ^ 2 / (2 * (A + B * R)) := by
            have : 0 ≤ (1 / (2 * (A + B * R))) * ((A + B * R) * s - A) ^ 2 := by positivity
            have e : (A + B * R) / 2 * s ^ 2 + A ^ 2 / (2 * (A + B * R)) - A * s =
                (1 / (2 * (A + B * R))) * ((A + B * R) * s - A) ^ 2 := by
              field_simp; ring
            linarith
          have e2 : A / 2 - δ = A ^ 2 / (2 * (A + B * R)) := by
            rw [hδ]; field_simp; ring
          have h5 : B * ‖x‖ * f x ≤ B * (R / 2) * s ^ 2 := by
            rw [hfs]; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
          rw [hfs] at h2 h5 ⊢
          rw [hM]
          linarith
        · rw [Set.indicator_of_notMem hxH]
          have h3 : B * ‖x‖ ≤ B * R := mul_le_mul_of_nonneg_left hxR hB
          have h4 : A * s ≤ A / 2 * s ^ 2 + A / 2 := by nlinarith [sq_nonneg (s - 1)]
          have h5 : B * ‖x‖ * f x ≤ B * R * s ^ 2 := by
            rw [hfs]; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
          rw [hfs] at h2 h5 ⊢
          simp only [sub_zero]
          rw [hM]
          linarith
      · have i1 : IntegrableOn (fun x => M * f x) C := hfi.const_mul M
        have i2 : IntegrableOn (fun _ : Plane => A / 2) C := integrableOn_const hfin.ne
        have i3 : IntegrableOn (fun x => H.indicator (fun _ => δ) x) C :=
          (integrableOn_const hfin.ne).indicator hHm
        have i12 : IntegrableOn (fun x => M * f x + A / 2) C := i1.add i2
        rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, hf1,
          setIntegral_const, integral_indicator_const _ hHm, hvolC]
        have : (volume.restrict C).real H = 1 / 4 := by
          rw [Measure.real, Measure.restrict_apply hHm, Set.inter_eq_left.mpr hHC, hHvol]
          norm_num
        rw [this]
        simp only [smul_eq_mul, one_mul, mul_one]
        rw [hδ, hM]
        field_simp
        ring_nf
        exact le_refl _
  intro g hg hpt hgle
  by_cases hI : IntegrableOn (fun x => a * Real.sqrt (f x) + b * ‖x‖ * f x) C
  · refine le_trans (integral_mono_ae hI hg ?_) hgle
    filter_upwards [hf0, ae_restrict_mem hCm] with x hx hxC
    exact hpt x hxC hx
  · rw [integral_undef hI]
    exact rhs_nonneg A B R hA hB hR
