import OMAStatements.S_mo_322350

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322350.main) := by
  intro h
  let K : Subgroup Unit := ⊤
  let φ : K →* (ℂ ≃ₗ[ℂ] ℂ) := 1
  have projectivePointsEqual (L M : Projectivization ℂ ℂ) : L = M := by
    rw [← L.mk_rep, ← M.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨L.rep / M.rep, by rw [smul_eq_mul, div_mul_cancel₀ _ M.rep_nonzero]⟩
  have hProjective : OMA.S_mo_322350.projectiveBundleTransitive K φ := by
    intro a b L M
    exact ⟨1, 1, Subsingleton.elim _ _, projectivePointsEqual _ _⟩
  obtain ⟨k, hk⟩ := (h Unit ℂ K φ).mp hProjective 0 1
  exact zero_ne_one ((φ k).map_zero.symm.trans hk)
