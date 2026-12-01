import OMAStatements.S_mo_394051

open CategoryTheory CategoryTheory.Limits

universe v u

local instance : Cat.opFunctor.{v, u}.IsEquivalence :=
  Cat.opEquivalence.isEquivalence_functor

theorem OMA.solution : type_of% @OMA.S_mo_394051.main := by
  intro J _ D c hc
  unfold OMA.S_mo_394051.presheaves
  exact ⟨isLimitOfPreserves _ hc.op⟩
