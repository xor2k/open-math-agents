import OMAStatements.S_mo_140228
open OMA.S_mo_140228

theorem OMA.solution : type_of% @OMA.S_mo_140228.main := by
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    linarith
  constructor
  · intro δ hδ
    let c : ℝ := δ / 2
    have hc : 0 < c := by
      dsimp [c]
      positivity
    refine ⟨rat c 1, ?_, ?_⟩
    · intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hnonneg : 0 ≤ c / (1 + x) :=
        div_nonneg hc.le (hpos x hx).le
      have hle : c / (1 + x) ≤ c := by
        apply (div_le_iff₀ (hpos x hx)).2
        nlinarith [mul_nonneg hc.le hx0]
      have hlt : c < δ := by
        dsimp [c]
        linarith
      simpa [rat, abs_of_nonneg hnonneg] using lt_of_le_of_lt hle hlt
    · intro u hu v hv huv
      constructor
      · refine ⟨c, 1, ?_, rfl, rfl⟩
        intro x hx
        simpa using ne_of_gt (hpos x hx)
      · intro a b hbu hbv hau hav
        simp only [rat, one_mul] at hau hav
        have hcu := (div_eq_div_iff hbu (ne_of_gt (hpos u hu))).mp hau
        have hcv := (div_eq_div_iff hbv (ne_of_gt (hpos v hv))).mp hav
        have hprod : c * (b - 1) * (v - u) = 0 := by
          linear_combination (1 + v) * hcu - (1 + u) * hcv
        have hb : b = 1 := by
          rcases mul_eq_zero.mp hprod with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact (ne_of_gt hc h).elim
            · exact sub_eq_zero.mp h
          · exact (huv (sub_eq_zero.mp h).symm).elim
        simp [hb]
  · intro x hx
    constructor
    · simp [rat]
    · simpa using ne_of_gt (hpos x hx)
