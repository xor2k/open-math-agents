import OMAStatements.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hf hY
  have hdiv (p : ℕ) (hp : p ∈ S) : f p / (p : ℝ) ≤ f p := by
    obtain ⟨hprime, hnonneg, _⟩ := hf p hp
    have hp_one : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast hprime.one_lt.le
    exact div_le_self hnonneg hp_one
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < 1 - f p / (p : ℝ) :=
    sub_pos.mpr ((hdiv p hp).trans_lt (hf p hp).2.2)
  apply le_trans _ hY
  apply Finset.prod_le_prod
  · intro p hp
    exact inv_nonneg.mpr (hpos p hp).le
  · intro p hp
    exact (inv_le_inv₀ (hpos p hp) (sub_pos.mpr (hf p hp).2.2)).mpr
      (sub_le_sub_left (hdiv p hp) 1)
