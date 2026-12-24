import OMAStatements.S_mo_17524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_17524.main := by
  intro ι s r _ k
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := Finset.card_le_card hp
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp, hc⟩ := Finset.exists_subset_card_eq
      (show (k + r.card).toNat ≤ s.card by omega)
    exact ⟨p, hp, by omega⟩
