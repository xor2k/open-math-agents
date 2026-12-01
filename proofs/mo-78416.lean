import OMAStatements.S_mo_78416

open OMA.S_mo_78416

theorem OMA.solution : type_of% @OMA.S_mo_78416.main := by
  classical
  intro n G _ _ _ _ ρ _ _ P _ _ _
  have hdim : Module.finrank ℂ (Square n) = n * n := by
    simp [Square, Module.finrank_matrix]
  have hgram (g : Fin (n * n) → G) :
      (Matrix.gram ℂ (fun i => coordinates n (orbit ρ P (g i)))).det ≠ 0 ↔
        LinearIndependent ℂ (orbit ρ P ∘ g) :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.trans
      ((coordinates n).toLinearMap.linearIndependent_iff
        (LinearMap.ker_eq_bot.mpr (coordinates n).injective))
  constructor
  · intro hspan
    obtain ⟨ι, a, _, haSpan, haIndep⟩ := exists_linearIndependent' ℂ (orbit ρ P)
    have : Finite ι := haIndep.finite
    let : Fintype ι := Fintype.ofFinite ι
    have hcard : Fintype.card ι = n * n := by
      rw [← finrank_span_eq_card haIndep, haSpan, hspan, finrank_top, hdim]
    let e := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨a ∘ e, (hgram (a ∘ e)).mpr (haIndep.comp e e.injective)⟩
  · rintro ⟨g, hg⟩
    have hgSpan := ((hgram g).mp hg).span_eq_top_of_card_eq_finrank' (by simp [hdim])
    rw [← top_le_iff, ← hgSpan]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨g i, rfl⟩)
