import OMAStatements.S_mo_229455
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_229455

section Transgression

local instance (C : CochainComplex) (n : Nat) : AddCommGroup (C.obj n) := C.inst n
local instance (K : Bicomplex) (p q : Nat) : AddCommGroup (K.obj p q) := K.inst p q

private lemma compareLifts (K : Bicomplex) (a c : K.obj 0 1) (b d : K.obj 1 0)
    (h : IsTransgressionLift K a b) (h' : IsTransgressionLift K c d)
    (e : InE2_01_Eq K a c) :
    InE2_20_Eq K (K.dh 1 0 b) (K.dh 1 0 d) := by
  obtain ⟨s, hs⟩ := e
  refine ⟨b - d + K.dh 0 0 s, ?_, ?_⟩
  · rw [map_add, map_sub, h.2, h'.2, K.comm 0 0, ← hs, map_sub,
      neg_sub_neg]
    exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _)
  · rw [map_add, map_sub, K.dh_sq 0 0]
    exact (add_zero _).symm

theorem OMA.solution : type_of% @OMA.S_mo_229455.main := by
  intro E K L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz⟩ := E.delta_surj 0 w
    obtain ⟨y, hy⟩ := E.exact_Z 1 (E.Z.d 0 z) (by rw [E.delta.comm 0, hz, hw])
    obtain ⟨x, hx⟩ := E.exact_Y 2 (E.Y.d 1 y) (by rw [E.v.comm 1, hy, E.Z.d_comp 0])
    refine ⟨z, y, x, ⟨hz, hy, hx⟩, E.u_inj 3 _ ?_⟩
    rw [E.u.comm 2, hx, E.Y.d_comp 1]
  · intro w z y x z' y' x' h h'
    obtain ⟨t, ht⟩ := E.exact_Z 0 (z - z') (by rw [map_sub, h.1, h'.1, sub_self]; rfl)
    obtain ⟨s, hs⟩ := E.exact_Y 1 (y - y' - E.Y.d 0 t) (by
      rw [map_sub, map_sub, h.2.1, h'.2.1, E.v.comm 0, ht, map_sub, sub_self]; rfl)
    refine ⟨s, sub_eq_zero.mp (E.u_inj 2 _ ?_)⟩
    rw [map_sub, map_sub, h.2.2, h'.2.2, E.u.comm 1, hs, map_sub,
      map_sub, E.Y.d_comp 0]
    exact sub_eq_zero.mpr (sub_zero _).symm
  · intro a b c d h h' e
    refine ⟨?_, K.dh_sq 1 0 b, compareLifts K a c b d h h' e⟩
    rw [K.comm 1 0, h.2, map_neg, K.dh_sq 0 1]
    exact neg_zero
  · intro w z y x h
    have ht : IsTransgressionLift K (L.b 0 z) (-(L.a 1 y)) := by
      refine ⟨L.b_dv 0 z, ?_⟩
      rw [map_neg, L.dv_a, h.2.1, L.b_dh 0]
    have he : K.dh 1 0 (-(L.a 1 y)) = -(L.iota 2 x) := by
      rw [map_neg, ← L.a_dh 1, ← h.2.2, L.a_u]
    refine ⟨ht, he, ?_⟩
    intro a b ha e
    rw [← he]
    exact compareLifts K _ _ _ _ ha ht e

end Transgression
