import OMAStatements.S_mo_120412
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_120412

theorem move_iff {C T : Type} [AddCommGroup C] (f : T → Fin 4 → C) (a b : C) :
    Move f a b ↔ ∃ t, b - a = boundary f t := by
  unfold Move boundary
  refine exists_congr fun t => ?_
  rw [← sub_eq_zero, ← sub_eq_zero (a := b - a)]
  have h : b + f t 1 + f t 3 - (a + f t 0 + f t 2)
      = b - a - (f t 0 - f t 1 + f t 2 - f t 3) := by abel
  rw [h]

theorem back {C T : Type} [AddCommGroup C] (f : T → Fin 4 → C) (z : C)
    (hz : z ∈ AddSubgroup.closure (Set.range (boundary f))) :
    ∀ x, Relation.EqvGen (Move f) x (x + z) := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨t, rfl⟩ := hz
    intro x
    exact .rel _ _ ((move_iff f _ _).2 ⟨t, by abel⟩)
  | zero => intro x; rw [add_zero]; exact .refl _
  | add a b _ _ ha hb =>
    intro x
    rw [← add_assoc]
    exact .trans _ _ _ (ha x) (hb (x + a))
  | neg a _ ha =>
    intro x
    have h := ha (x + -a)
    rw [neg_add_cancel_right] at h
    exact .symm _ _ h

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_120412.main := by
  intro C T _ f x y
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨t, ht⟩ := (OMA_Helpers.move_iff f a b).1 h
      rw [ht]
      exact AddSubgroup.subset_closure ⟨t, rfl⟩
    | refl a => rw [sub_self]; exact zero_mem _
    | symm a b _ ih => rw [← neg_sub]; exact neg_mem ih
    | trans a b c _ _ h1 h2 =>
      rw [← sub_add_sub_cancel c b a]
      exact add_mem h2 h1
  · intro h
    have := OMA_Helpers.back f _ h x
    rwa [add_sub_cancel] at this
