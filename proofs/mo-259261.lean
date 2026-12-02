import OMAStatements.S_mo_259261
import Mathlib

namespace H259261
open CategoryTheory CategoryTheory.Limits
universe v u
def iso {C : Type u} [Category.{v} C] (T : Monad C) : T.free ⋙ T.forget ≅ (T : C ⥤ C) :=
  NatIso.ofComponents (fun X => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
end H259261

open CategoryTheory CategoryTheory.Limits H259261 in
theorem OMA.solution : type_of% @OMA.S_mo_259261.main := by
  intro C _ T
  constructor
  · intro h
    exact Functor.isRightAdjoint_of_iso (iso T)
  · intro hc h
    have : (T.free ⋙ T.forget).IsRightAdjoint := Functor.isRightAdjoint_of_iso (iso T).symm
    exact isRightAdjoint_triangle_lift_monadic T.forget
