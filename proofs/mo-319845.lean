import OMAStatements.S_mo_319845
import Mathlib

open MeasureTheory OMA.S_mo_319845

theorem OMA.solution : type_of% @OMA.S_mo_319845.main := by
  intro B hB
  have hsB : 0 < Real.sinh (B/2) := Real.sinh_pos_iff.mpr (by linarith)
  have hwB : 0 < width B := by
    unfold width
    exact Real.arsinh_pos_iff.mpr (by positivity)
  set W := width B / 2 with hW
  have hW0 : 0 < W := by positivity
  refine ⟨B * Real.cosh W / W, by positivity, ?_⟩
  intro C P _ μ _ pants l len area hne hl harea hlen hcol
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ha, ?_⟩
  obtain ⟨hla, hlB⟩ := hl a ha
  have hWl : W < width (l a) := by
    have : width B ≤ width (l a) := by
      unfold width
      apply Real.arsinh_le_arsinh.mpr
      apply one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr (by linarith))
      exact Real.sinh_le_sinh.mpr (by linarith)
    linarith
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p, rfl⟩
  show len p a ^ 2 / area p ≤ B * Real.cosh W / W
  obtain ⟨ρ, hae, hint, harea'⟩ := hcol a ha W hW0 hWl p
  have hA := harea p
  have hL := hlen p a
  set S := ∫ t, ∫ z, (ρ t z)^2 * circ (l a) W t ∂μ ∂μ with hS
  have key : ∀ k : ℝ, 0 < k → 2 * len p a ≤ k * S + l a * Real.cosh W / k := by
    intro k hk
    have h1 : ∀ᵐ t ∂μ, 2 * len p a ≤
        k * (∫ z, (ρ t z)^2 * circ (l a) W t ∂μ) + l a * Real.cosh W / k := by
      filter_upwards [hae] with t ⟨hi1, hi2, hle⟩
      have hc0 : 0 ≤ circ (l a) W t := by unfold circ; positivity
      have hcK : circ (l a) W t ≤ l a * Real.cosh W := by
        unfold circ
        apply mul_le_mul_of_nonneg_left _ hla.le
        rw [Real.cosh_le_cosh]
        have h0 := t.2.1
        have h1' := t.2.2
        rw [abs_of_nonneg (by positivity), abs_of_pos hW0]
        nlinarith
      have h2 : ∫ z, ρ t z * circ (l a) W t ∂μ ≤
          ∫ z, ((k * ((ρ t z)^2 * circ (l a) W t)) + circ (l a) W t / k) / 2 ∂μ := by
        apply integral_mono hi1 (((hi2.const_mul k).add (integrable_const _)).div_const 2)
        intro z
        have e : (k * ((ρ t z)^2 * circ (l a) W t) + circ (l a) W t / k) / 2
            - ρ t z * circ (l a) W t = circ (l a) W t * (k * ρ t z - 1)^2 / (2 * k) := by
          field_simp; ring
        have : 0 ≤ circ (l a) W t * (k * ρ t z - 1)^2 / (2 * k) := by positivity
        simp only [Pi.add_apply]
        linarith
      rw [integral_div, integral_add (hi2.const_mul k) (integrable_const _),
        integral_const_mul, integral_const] at h2
      simp at h2
      have : circ (l a) W t / k ≤ l a * Real.cosh W / k :=
        div_le_div_of_nonneg_right hcK hk.le
      linarith
    have h3 := integral_mono_ae (integrable_const (2 * len p a))
      ((hint.const_mul k).add (integrable_const (l a * Real.cosh W / k))) h1
    simp only [Pi.add_apply] at h3
    rw [integral_add (hint.const_mul k) (integrable_const _),
      integral_const, integral_const] at h3
    simp at h3
    rw [integral_const_mul] at h3
    exact h3
  have hS' : W * S ≤ area p := harea'
  rcases eq_or_lt_of_le hL with h0 | hpos
  · rw [← h0]; simp; positivity
  · have := key (len p a * W / area p) (by positivity)
    have e1 : len p a * W / area p * S ≤ len p a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hA]
      nlinarith
    have e2 : l a * Real.cosh W / (len p a * W / area p)
        = l a * Real.cosh W * area p / (len p a * W) := by
      field_simp
    rw [e2] at this
    have e3 : len p a ≤ l a * Real.cosh W * area p / (len p a * W) := by linarith
    rw [le_div_iff₀ (by positivity)] at e3
    rw [div_le_div_iff₀ hA hW0]
    have : l a * Real.cosh W * area p ≤ B * Real.cosh W * area p := by
      have := Real.cosh_pos W
      gcongr
    nlinarith
