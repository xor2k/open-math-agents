import OMAStatements.S_mo_231932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp0 hp1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  constructor
  · intro x hx0 hx1
    simp only [OMA.S_mo_231932.enc, OMA.S_mo_231932.dec]
    by_cases hxp : x < p
    · simp only [hxp, ↓reduceIte]
      refine ⟨div_nonneg hx0 hp0.le, (div_lt_one hp0).mpr hxp, ?_⟩
      exact mul_div_cancel₀ x hp0.ne'
    · simp only [hxp, Bool.false_eq_true, ↓reduceIte]
      have hpx : p ≤ x := not_lt.mp hxp
      refine ⟨div_nonneg (sub_nonneg.mpr hpx) h1p.le, (div_lt_one h1p).mpr (by linarith), ?_⟩
      rw [mul_div_cancel₀ _ h1p.ne']
      ring
  · intro b u hu0 hu1
    cases b
    · simp only [OMA.S_mo_231932.dec, OMA.S_mo_231932.enc, Bool.false_eq_true, ↓reduceIte]
      have hnonneg : 0 ≤ p + (1 - p) * u := add_nonneg hp0.le (mul_nonneg h1p.le hu0)
      have hlt1 : p + (1 - p) * u < 1 := by nlinarith
      have hnot : ¬ (p + (1 - p) * u < p) := by
        rw [not_lt, le_add_iff_nonneg_right]
        exact mul_nonneg h1p.le hu0
      refine ⟨hnonneg, hlt1, ?_⟩
      simp only [hnot, ↓reduceIte, Prod.mk.injEq, true_and]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h1p.ne']
    · simp only [OMA.S_mo_231932.dec, OMA.S_mo_231932.enc, ↓reduceIte]
      have hnonneg : 0 ≤ p * u := mul_nonneg hp0.le hu0
      have hltp : p * u < p := by nlinarith
      have hlt1 : p * u < 1 := lt_trans hltp hp1
      refine ⟨hnonneg, hlt1, ?_⟩
      simp only [hltp, ↓reduceIte, Prod.mk.injEq, true_and]
      exact mul_div_cancel_left₀ u hp0.ne'
