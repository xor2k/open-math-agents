import OMAStatements.S_mo_385417
import Mathlib.Data.ZMod.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385417.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ (ZMod 1) (Int.castRingHom _) (by
    intro p hp
    exfalso
    apply hp.ne_top
    apply top_unique
    intro x _
    rw [Subsingleton.elim x (0 : ZMod 1)]
    exact p.zero_mem)
  exact zero_ne_one (e.injective (Subsingleton.elim (e 0) (e 1)))
