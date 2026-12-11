import OMAStatements.S_mo_353186

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_353186.main := by
  rintro ⟨W, _, _, ev, coev, C, hC, hid⟩
  have hsupp : ∀ t : TensorProduct ℚ (ℕ →₀ ℚ) W,
      ∃ S : Finset ℕ, ∀ (x : ℕ →₀ ℚ) (n : ℕ), n ∉ S → (C t x) n = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      refine ⟨∅, fun x n _ => ?_⟩
      simp
    | tmul v w =>
      refine ⟨v.support, fun x n hn => ?_⟩
      rw [hC v w x]
      simp [Finsupp.notMem_support_iff.mp hn]
    | add t₁ t₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨S₁, hS₁⟩
      rcases ih₂ with ⟨S₂, hS₂⟩
      refine ⟨S₁ ∪ S₂, fun x n hn => ?_⟩
      simp only [Finset.mem_union, not_or] at hn
      simp [hS₁ x n hn.1, hS₂ x n hn.2]
  rcases hsupp (coev 1) with ⟨S, hS⟩
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset S
  have h1 := hS (Finsupp.single N 1) N hN
  rw [hid] at h1
  simp at h1
