import OMAStatements.S_mo_368848
open OMA.S_mo_368848
open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_368848.main := by
  intro L T hInf hUniversal
  obtain ⟨M, hM⟩ := hUniversal
  let κ := max (2 ^ Cardinal.mk (M : Type _)) (max L.card ℵ₀)
  have hω : ℵ₀ ≤ κ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL : L.card ≤ κ := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨N, hN⟩ := FirstOrder.Language.Theory.exists_model_card_eq hInf κ hω (by
    simpa using hL)
  obtain ⟨f⟩ := hM N
  have hNM : Cardinal.mk (N : Type _) ≤ Cardinal.mk (M : Type _) :=
    Cardinal.mk_le_of_injective f.injective
  have hlt : Cardinal.mk (M : Type _) < κ :=
    lt_of_lt_of_le (Cardinal.cantor _) (le_max_left _ _)
  exact (not_le_of_gt hlt) (hN ▸ hNM)
