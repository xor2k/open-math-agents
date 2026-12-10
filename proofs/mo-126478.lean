import OMAStatements.S_mo_126478
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_126478.main := by
  intro Ω _ P _ σ X x0 t w hσ0 ht hσnn hX0 hI hwI hw hbound hmeas hWint
  have ha : 0 < σ x0 ^ 2 := by positivity
  have h4 : (σ x0)^4 = (σ x0 ^ 2)^2 := by ring
  generalize hadef : σ x0 ^ 2 = a at ha h4 hbound
  have key : ∀ ω, ∀ δ, 0 < δ → δ ≤ t →
      δ * (a - δ * OMA.S_mo_126478.timeWeight w t ω) ≤ OMA.S_mo_126478.timeEnergy σ X t ω := by
    intro ω δ hδ hδt
    have hsub1 : Set.uIcc 0 δ ⊆ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le hδ.le]; exact Set.Icc_subset_Icc le_rfl hδt
    have hsub2 : Set.uIcc δ t ⊆ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le hδt]; exact Set.Icc_subset_Icc hδ.le le_rfl
    have h1 := (hI ω).mono_set hsub1
    have h3 := (hI ω).mono_set hsub2
    have g1 := (hwI ω).mono_set hsub1
    have g3 := (hwI ω).mono_set hsub2
    have eE : OMA.S_mo_126478.timeEnergy σ X t ω
        = (∫ s in (0:ℝ)..δ, (σ (X s ω))^2) + ∫ s in δ..t, (σ (X s ω))^2 := by
      unfold OMA.S_mo_126478.timeEnergy
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h3).symm
    have eW : OMA.S_mo_126478.timeWeight w t ω
        = (∫ s in (0:ℝ)..δ, w s ω) + ∫ s in δ..t, w s ω := by
      unfold OMA.S_mo_126478.timeWeight
      exact (intervalIntegral.integral_add_adjacent_intervals g1 g3).symm
    have hJ : 0 ≤ ∫ s in δ..t, (σ (X s ω))^2 :=
      intervalIntegral.integral_nonneg hδt (fun s _ => sq_nonneg _)
    have hK : 0 ≤ ∫ s in δ..t, w s ω :=
      intervalIntegral.integral_nonneg hδt (fun s hs => hw ω s ⟨by linarith [hs.1], hs.2⟩)
    have hmono : ∫ s in (0:ℝ)..δ, (a - δ^2 * w s ω) ≤ ∫ s in (0:ℝ)..δ, (σ (X s ω))^2 := by
      apply intervalIntegral.integral_mono_on hδ.le
      · exact (intervalIntegrable_const).sub (g1.const_mul _)
      · exact h1
      · intro s hs
        have hs0 : 0 ≤ s := hs.1
        have hst : s ≤ t := le_trans hs.2 hδt
        have hb := hbound ω s ⟨hs0, hst⟩
        have hw0 := hw ω s ⟨hs0, hst⟩
        have hs2 : s^2 ≤ δ^2 := by nlinarith [hs.2]
        have := abs_le.mp hb
        nlinarith [mul_le_mul_of_nonneg_right hs2 hw0]
    have hcalc : ∫ s in (0:ℝ)..δ, (a - δ^2 * w s ω)
        = a * δ - δ^2 * ∫ s in (0:ℝ)..δ, w s ω := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (g1.const_mul _)]
      rw [intervalIntegral.integral_const_mul]
      simp
      ring
    rw [hcalc] at hmono
    rw [eE, eW]
    have := mul_nonneg (sq_nonneg δ) hK
    nlinarith
  have hbd : ∀ ω, 0 < OMA.S_mo_126478.timeEnergy σ X t ω ∧
      t / OMA.S_mo_126478.timeEnergy σ X t ω
        ≤ 2 / a + 4 * t / a^2 * OMA.S_mo_126478.timeWeight w t ω := by
    intro ω
    have hW : 0 ≤ OMA.S_mo_126478.timeWeight w t ω :=
      intervalIntegral.integral_nonneg ht.le (fun s hs => hw ω s hs)
    have hpos : 0 ≤ 4 * t / a^2 * OMA.S_mo_126478.timeWeight w t ω := by positivity
    generalize hEd : OMA.S_mo_126478.timeEnergy σ X t ω = E at *
    generalize hWd : OMA.S_mo_126478.timeWeight w t ω = W at *
    by_cases hc : t * W ≤ a / 2
    · have k := key ω t ht le_rfl
      rw [hEd, hWd] at k
      have hE : t * a / 2 ≤ E := by nlinarith
      have hE0 : 0 < E := by have : 0 < t * a / 2 := by positivity
                             linarith
      refine ⟨hE0, ?_⟩
      have : t / E ≤ 2 / a := by
        rw [div_le_iff₀ hE0]
        calc t = 2 / a * (t * a / 2) := by field_simp
          _ ≤ 2 / a * E := by gcongr
      linarith
    · have hc : a / 2 < t * W := not_le.mp hc
      have hWp : 0 < W := by
        by_contra hh
        have hh : W ≤ 0 := not_lt.mp hh
        nlinarith
      have hδ : 0 < a / (2 * W) := by positivity
      have hδt : a / (2 * W) ≤ t := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have k := key ω _ hδ hδt
      rw [hEd, hWd] at k
      have e2 : a / (2 * W) * (a - a / (2 * W) * W) = a^2 / (4 * W) := by
        field_simp; ring
      rw [e2] at k
      have hE0 : 0 < E := lt_of_lt_of_le (by positivity) k
      refine ⟨hE0, ?_⟩
      have : t / E ≤ 4 * t / a^2 * W := by
        rw [div_le_iff₀ hE0]
        calc t = 4 * t / a^2 * W * (a^2 / (4 * W)) := by field_simp
          _ ≤ 4 * t / a^2 * W * E := by gcongr
      have h2 : 0 ≤ 2 / a := by positivity
      linarith
  have hB : Integrable (fun ω => 2 / a + 4 * t / a^2 * OMA.S_mo_126478.timeWeight w t ω) P :=
    (integrable_const _).add (hWint.const_mul _)
  have hint : Integrable (fun ω => t / OMA.S_mo_126478.timeEnergy σ X t ω) P := by
    refine Integrable.mono' hB ((measurable_const.div hmeas).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (div_nonneg ht.le (hbd ω).1.le)]
    exact (hbd ω).2
  refine ⟨hint, ?_⟩
  rw [h4]
  calc ∫ ω, t / OMA.S_mo_126478.timeEnergy σ X t ω ∂P
      ≤ ∫ ω, (2 / a + 4 * t / a^2 * OMA.S_mo_126478.timeWeight w t ω) ∂P :=
        integral_mono hint hB (fun ω => (hbd ω).2)
    _ = 2 / a + 4 * t / a^2 * ∫ ω, OMA.S_mo_126478.timeWeight w t ω ∂P := by
        rw [integral_add (integrable_const _) (hWint.const_mul _), integral_const,
          integral_const_mul]
        simp
