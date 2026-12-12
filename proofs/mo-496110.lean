import OMAStatements.S_mo_496110
import Mathlib.Algebra.Group.Action.Basic

open OMA.S_mo_496110

theorem OMA.solution : type_of% @OMA.S_mo_496110.main := by
  intro K W Φ X _ _ _ _ _ l S N c T hzero hs hdec hN hmul hc hT hcomp hint
  have law (u v : W) (h : l (u * v) = l u + l v) (f : X → K) :
      normOp N c T (u * v) f = normOp N c T u (normOp N c T v f) := by
    obtain ⟨hd, he⟩ := hmul u v h
    unfold normOp
    rw [hcomp u v h]
    apply congrArg (T u)
    funext x
    rw [hint v (fun y => ∏ a ∈ N u, c a y)]
    apply congrArg (fun g => T v g x)
    funext y
    rw [he, Finset.prod_union hd, Finset.prod_image (MulAction.injective v⁻¹).injOn]
    have eq (a : Φ) : c (v⁻¹ • a) y = c a (v • y) := by
      simpa only [smul_inv_smul] using (hc v (v⁻¹ • a) y).symm
    simp only [eq]
    rw [mul_comm (∏ a ∈ N v, c a y), mul_assoc]
  refine ⟨law, ?_⟩
  intro F hF hFm hFs w
  induction w using WellFounded.induction (measure l).wf with
  | h w ih =>
    intro f
    by_cases hz : l w = 0
    · rw [hzero w hz, hF]
      simp only [normOp, hN, Finset.prod_empty, one_mul, hT]
    obtain ⟨s, hS, v, rfl, hv⟩ := hdec w (Nat.pos_of_ne_zero hz)
    have ha : l (s * v) = l s + l v := by rw [hs s hS, hv]
    have lt : l v < l (s * v) := by rw [hv, Nat.add_comm]; exact Nat.lt_succ_self _
    rw [hFm s v ha, law s v ha, hFs s hS, ih v lt f]
