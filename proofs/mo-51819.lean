import OMAStatements.S_mo_51819
open OMA.S_mo_51819

theorem OMA.solution : type_of% @OMA.S_mo_51819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ r h
    have le_all (y z : L) : y ≤ z :=
      le_sup_right.trans ((h (r y z) y z).mpr le_rfl)
    exact ⟨fun y z => le_antisymm (le_all y z) (le_all z y)⟩
  · refine ⟨fun y z => y → z, ?_⟩
    intro x y z
    change (x ∧ y → z) ↔ (x → y → z)
    exact ⟨fun h hx hy => h ⟨hx, hy⟩, fun h hxy => h hxy.1 hxy.2⟩
  · rintro ⟨r, h⟩
    have hmeet : (r 0 0 + 1) ⊓ 0 ≤ 0 := by
      rw [inf_eq_right.mpr (Nat.zero_le _)]
    exact Nat.not_succ_le_self (r 0 0) ((h (r 0 0 + 1) 0 0).mp hmeet)
