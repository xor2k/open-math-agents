import OMAStatements.S_mo_178711

/-!
For `K = 1`, every summand is an empty product, so the objective is constant.
With `N = 2`, the configuration `(0, 1)` is optimal and has two distinct values.
-/

open OMA.S_mo_178711

private lemma value_one {N : ℕ} (x : Fin N → ℝ) : value N 1 x = N := by
  simp [value, Finset.powersetCard_one, Finset.filter_singleton]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178711.main) := by
  intro h
  let x : Fin 2 → ℝ := fun i => (i.val : ℝ)
  have hx_admissible : admissible 2 x := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact Nat.cast_le.mpr hij
    · intro i
      exact ⟨Nat.cast_nonneg _, Nat.cast_le_one.mpr (Nat.le_of_lt_succ i.isLt)⟩
  have hx_optimal : ∀ y : Fin 2 → ℝ, admissible 2 y → value 2 1 y ≤ value 2 1 x := by
    intro y _
    simp only [value_one, le_refl]
  have hx_injective : Function.Injective x := by
    intro i j hij
    exact Fin.val_injective (Nat.cast_inj.mp hij)
  have hcard := h 2 1 le_rfl (by decide) x hx_admissible hx_optimal
  rw [Finset.card_image_of_injective _ hx_injective, Finset.card_univ, Fintype.card_fin] at hcard
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hcard
