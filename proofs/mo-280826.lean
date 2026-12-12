import OMAStatements.S_mo_280826
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Coset.Card

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_280826.main := by
  intro F _ f hf
  let : Fact (f.map (algebraMap F f.SplittingField)).Splits :=
    ⟨SplittingField.splits f⟩
  have h := Subgroup.card_dvd_of_injective (Gal.galActionHom f f.SplittingField)
    (Gal.galActionHom_injective f f.SplittingField)
  rwa [Nat.card_perm, Nat.card_eq_fintype_card (α := ↥(f.rootSet f.SplittingField)),
    card_rootSet_eq_natDegree hf (SplittingField.splits f)] at h
