import OMAStatements.S_mo_310913

open OMA.S_mo_310913

theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  constructor
  · intro a b c d hCoupling
    unfold coupling at hCoupling
    obtain ⟨ha, hb, hc, hd, hab, hcd, hac, hbd⟩ := hCoupling
    refine mul_le_mul_of_nonneg_left ?_ hD
    apply abs_le.mpr
    constructor <;> linarith
  · by_cases h : p ≤ 1 / 2
    · refine ⟨p, 1 / 2 - p, 0, 1 / 2, ?_, ?_⟩
      · unfold coupling
        exact ⟨hp, by linarith, by linarith, by linarith,
          by ring, by ring, by ring, by ring⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    · have h' : (1 / 2 : ℝ) ≤ p := le_of_lt (lt_of_not_ge h)
      refine ⟨1 / 2, 0, p - 1 / 2, 1 - p, ?_, ?_⟩
      · unfold coupling
        exact ⟨by linarith, by linarith, sub_nonneg.mpr h', sub_nonneg.mpr hp1,
          by ring, by ring, by ring, by ring⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h')]
        ring
