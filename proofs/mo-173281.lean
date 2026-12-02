import OMAStatements.S_mo_173281
import Mathlib

private theorem conjugation_solves {G : Type*} [Group G] (u v : G) :
    OMA.S_mo_173281.solves (MulAut.conj u) (MulAut.conj u) u v (u * v) := by
  simp only [OMA.S_mo_173281.solves, MulAut.conj_apply]
  group

theorem OMA.solution : type_of% @OMA.S_mo_173281.main := by
  refine ⟨fun _ _ u v => conjugation_solves u v, ?_⟩
  let u := FreeGroup.of false
  let v := FreeGroup.of true
  refine ⟨MulAut.conj u, MulAut.conj u, u, v, u * v,
    Commute.refl _, conjugation_solves u v, ?_⟩
  intro h
  have words := congrArg FreeGroup.toWord h.eq
  have distinct : (u * v).toWord ≠ (v * u).toWord := by
    simp only [u, v, FreeGroup.toWord_mul, FreeGroup.toWord_of]
    decide
  exact distinct words
