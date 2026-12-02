import OMAStatements.S_mo_403687
import Mathlib

open Module

theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  classical
  have hix : LinearIndepOn K id ({x} : Set V) := LinearIndepOn.singleton (v := id) hx
  have hiy : LinearIndepOn K id ({y} : Set V) := LinearIndepOn.singleton (v := id) hy
  let b := Basis.extend hix
  let b' := Basis.extend hiy
  have hxm : x ∈ hix.extend (Set.subset_univ _) := hix.subset_extend _ rfl
  have hym : y ∈ hiy.extend (Set.subset_univ _) := hiy.subset_extend _ rfl
  haveI : Finite (hix.extend (Set.subset_univ _)) := Module.Finite.finite_basis b
  haveI : Finite (hiy.extend (Set.subset_univ _)) := Module.Finite.finite_basis b'
  let e := b.indexEquiv b'
  let e' := e.trans (Equiv.swap (e ⟨x, hxm⟩) ⟨y, hym⟩)
  refine ⟨b.equiv b' e', ?_⟩
  have h1 : b ⟨x, hxm⟩ = x := Basis.extend_apply_self hix _
  have h2 : b' ⟨y, hym⟩ = y := Basis.extend_apply_self hiy _
  calc b.equiv b' e' x = b.equiv b' e' (b ⟨x, hxm⟩) := by rw [h1]
    _ = y := by rw [Basis.equiv_apply]; simp [e', h2]
