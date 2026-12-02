import OMAStatements.S_arxiv_1906_09006
import Mathlib

namespace OMA.DisproofArxiv
open OMA.S_arxiv_1906_09006

def ComOp : Operad where
  ops _ := Unit
  unit := ()
  comp _ _ := ()
  relabel _ _ := ()
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  comp_relabel _ _ _ _ _ _ := rfl
  unit_comp _ := rfl
  comp_unit _ := rfl
  assoc _ _ _ := rfl

def NatAlg : OpAlgebra ComOp where
  carrier := ℕ
  act _ x := ∑ i, x i
  act_unit x := by show ∑ i, x i = x 0; simp
  act_comp c d x := by
    show ∑ i, x i = _
    rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  act_relabel e c x := by
    show ∑ i, x i = ∑ i, x (e i)
    exact (Equiv.sum_comp e x).symm

def sq : EndOp ComOp 1 where
  app A x := A.act (n := 2) () (fun _ => x 0)
  naturality _ _ f _ := f.map_act (n := 2) () _

end OMA.DisproofArxiv

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro h
  obtain ⟨c, hc⟩ := (h OMA.DisproofArxiv.ComOp 1).2 OMA.DisproofArxiv.sq
  have := congrArg (fun E => E.app OMA.DisproofArxiv.NatAlg (fun _ => (1 : ℕ) : Fin 1 → ℕ)) hc
  simp [OMA.S_arxiv_1906_09006.unitMap, OMA.DisproofArxiv.sq, OMA.DisproofArxiv.NatAlg] at this
