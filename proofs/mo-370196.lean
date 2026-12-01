import OMAStatements.S_mo_370196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370196.main := by
  intro R _ p _ _
  let : Module R R := (frobenius R p).toAlgebra.toModule
  change Module.Flat R R ↔ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  exact ⟨fun h _ _ _ hax => h hax, fun h n a x hax => h n a x hax⟩
