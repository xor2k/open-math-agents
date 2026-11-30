import OMAStatements.S_mo_215207
import Mathlib

namespace T215207
open OMA.S_mo_215207 PowerSeries

lemma mvC (r : ℂ) : (MvPowerSeries.C r : Series) = PowerSeries.C r := rfl

lemma cc_subst {g : Series} (hg : constantCoeff g = 0) (f : Series) :
    constantCoeff (f.subst g) = constantCoeff f := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  conv_lhs => rw [eq_X_mul_shift_add_const f]
  rw [subst_add hs, subst_mul hs, subst_X hs, subst_C, mvC]
  simp [hg]

lemma coeff1_subst {g : Series} (hg : constantCoeff g = 0) (f : Series) :
    coeff 1 (f.subst g) = coeff 1 f * coeff 1 g := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have hcc := cc_subst hg (mk fun p => coeff (p + 1) f)
  conv_lhs => rw [eq_X_mul_shift_add_const f]
  rw [subst_add hs, subst_mul hs, subst_X hs, subst_C, mvC]
  rw [map_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [hg, hcc, mul_comm]

lemma crossed (χ : ℂ → ℂ) (hχ : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) :
    IsCrossedHom (fun h => PowerSeries.C (χ (h.val.coeff 1))) := by
  intro h1 h2
  have hg := h1.2.1
  refine ⟨⟨h2.val.subst h1.val, ?_, ?_⟩, rfl, ?_⟩
  · rw [cc_subst hg]; exact h2.2.1
  · rw [coeff1_subst hg]; exact mul_ne_zero h2.2.2 h1.2.2
  · show PowerSeries.C (χ (coeff 1 (h2.val.subst h1.val))) =
      PowerSeries.C (χ (h1.val.coeff 1)) + (PowerSeries.C (χ (h2.val.coeff 1))).subst h1.val
    rw [coeff1_subst hg, subst_C, mvC, hχ _ _ h2.2.2 h1.2.2, map_add, add_comm]

lemma key (χ : ℂ → ℂ) (g : Series) (c : ℂ)
    (H : ∀ h : ChangeOfVariable, PowerSeries.C (χ (h.val.coeff 1)) = principal g h + c • logRatio h)
    (h : ChangeOfVariable) : χ (h.val.coeff 1) = c * constantCoeff (logRatio h) := by
  have := congrArg constantCoeff (H h)
  simp only [principal, map_add, map_sub, cc_subst h.2.1, sub_self, zero_add,
    constantCoeff_C] at this
  rw [this]
  simp

noncomputable def mono (a : ℂ) (ha : a ≠ 0) : ChangeOfVariable :=
  ⟨PowerSeries.monomial 1 a, by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial]; simp, by simpa using ha⟩

lemma mono_coeff (a : ℂ) (ha : a ≠ 0) : (mono a ha).val.coeff 1 = a := by
  simp [mono]

lemma logAdd (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := by
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]

end T215207

open OMA.S_mo_215207 T215207 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215207.main) := by
  intro H
  have hv : Real.sqrt 2 ∉ Submodule.span ℚ {(1 : ℝ)} := by
    intro hm
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hm
    apply irrational_sqrt_two
    exact ⟨q, by rw [← hq]; simp⟩
  obtain ⟨f, hf2, hf1⟩ := Submodule.exists_le_ker_of_notMem hv
  have hf1' : f 1 = 0 := hf1 (Submodule.mem_span_singleton_self 1)
  let χ1 : ℂ → ℂ := fun a => ((Real.log ‖a‖ : ℝ) : ℂ)
  let χ2 : ℂ → ℂ := fun a => ((f (Real.log ‖a‖) : ℚ) : ℂ)
  have c1 : IsCrossedHom (fun h => PowerSeries.C (χ1 (h.val.coeff 1))) := by
    apply crossed
    intro a b ha hb
    simp only [χ1]
    rw [logAdd a b ha hb]; push_cast; ring
  have c2 : IsCrossedHom (fun h => PowerSeries.C (χ2 (h.val.coeff 1))) := by
    apply crossed
    intro a b ha hb
    simp only [χ2]
    rw [logAdd a b ha hb, map_add]; push_cast; ring
  obtain ⟨g1, k1, H1⟩ := H _ c1
  obtain ⟨g2, k2, H2⟩ := H _ c2
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  have hs : ((Real.exp (Real.sqrt 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have e1 := key χ1 g1 k1 H1 (mono _ he)
  have e2 := key χ2 g2 k2 H2 (mono _ he)
  have e3 := key χ2 g2 k2 H2 (mono _ hs)
  rw [mono_coeff] at e1 e2 e3
  generalize constantCoeff (logRatio (mono _ he)) = J1 at e1 e2
  generalize constantCoeff (logRatio (mono _ hs)) = J2 at e3
  simp only [χ1, χ2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_exp] at e1 e2 e3
  rw [hf1'] at e2
  have hJ : J1 ≠ 0 := by
    intro h0; rw [h0] at e1; simp at e1
  have hk2 : k2 = 0 := by
    push_cast at e2
    rcases mul_eq_zero.mp e2.symm with h | h
    · exact h
    · exact absurd h hJ
  rw [hk2, zero_mul] at e3
  apply hf2
  exact_mod_cast e3
