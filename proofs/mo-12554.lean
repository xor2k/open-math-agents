import OMAStatements.S_mo_12554
import Mathlib.LinearAlgebra.Matrix.DotProduct

open OMA.S_mo_12554

namespace OMA.Solution_mo_12554

private lemma column_sum {V E : Type} [Fintype V] [DecidableEq V]
    (src tgt : E → V) (e : E) :
    (∑ v : V, incidenceMat src tgt v e) = 0 := by
  simp [incidenceMat, Finset.sum_sub_distrib]

private lemma boundary_cons {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (s : E × Bool) (rest : List (E × Bool)) (v : V) :
    Matrix.mulVec (incidenceMat src tgt) (walkChain (s :: rest)) v =
      ((if v = stepHead src tgt s then 1 else 0) -
        (if v = stepTail src tgt s then 1 else 0)) +
      Matrix.mulVec (incidenceMat src tgt) (walkChain rest) v := by
  rcases s with ⟨e, b⟩
  cases b <;>
    simp [walkChain, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib,
      mul_ite, stepHead, stepTail, incidenceMat, neg_sub]

private lemma telescoping {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (s : E × Bool) (rest : List (E × Bool))
    (hw : IsOrientedWalk src tgt (s :: rest)) (v : V) :
    Matrix.mulVec (incidenceMat src tgt) (walkChain (s :: rest)) v =
      (if v = stepHead src tgt (rest.getLastD s) then 1 else 0) -
      (if v = stepTail src tgt s then 1 else 0) := by
  induction rest generalizing s with
  | nil =>
    rw [boundary_cons, show ([] : List (E × Bool)).getLastD s = s from rfl]
    simp [walkChain]
  | cons t rest ih =>
    rcases hw with ⟨link, tail⟩
    rw [boundary_cons, ih t tail, link,
      show (t :: rest).getLastD s = rest.getLastD t by cases rest <;> rfl]
    omega

private lemma energy {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (d0 : Matrix V E Int) (d1 : Matrix E F Int) (x : E → Int) :
    dotProduct x (Matrix.mulVec (laplacian1 d0 d1) x) =
      dotProduct (d0.mulVec x) (d0.mulVec x) +
      dotProduct (d1.transpose.mulVec x) (d1.transpose.mulVec x) := by
  unfold laplacian1
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x d0.transpose, Matrix.vecMul_transpose,
    Matrix.dotProduct_mulVec x d1, Matrix.mulVec_transpose]

private lemma square_nonneg {ι : Type} [Fintype ι] (x : ι → Int) :
    0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

end OMA.Solution_mo_12554

open OMA.Solution_mo_12554

theorem OMA.solution : type_of% @OMA.S_mo_12554.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V E _ _ _ src tgt
    refine ⟨column_sum src tgt, ?_⟩
    intro x
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.sum_mul, column_sum src tgt e, zero_mul]
  · intro V E _ _ _ src tgt
    exact telescoping src tgt
  · intro V E F _ _ _ src tgt bdry closed
    ext v f
    change Matrix.mulVec (incidenceMat src tgt) (walkChain (bdry f)) v = 0
    have hc := closed f
    cases h : bdry f with
    | nil => simp [walkChain]
    | cons s rest =>
      rw [h] at hc
      rcases hc with ⟨hw, last⟩
      rw [telescoping src tgt s rest hw v, last, sub_self]
  · intro V E _ _ src tgt x
    rw [funext_iff]
    refine forall_congr' fun v => ?_
    simp [Matrix.mulVec, dotProduct, incidenceMat, sub_mul, ite_mul,
      Finset.sum_sub_distrib, sub_eq_zero]
  · intro V E F _ _ _ d0 d1
    refine ⟨?_, energy d0 d1, ?_, ?_⟩
    · simp [laplacian1, Matrix.transpose_mul]
    · intro x
      constructor
      · intro hx
        have h := energy d0 d1 x
        rw [hx, dotProduct_zero] at h
        have hz := (add_eq_zero_iff_of_nonneg (square_nonneg (d0.mulVec x))
          (square_nonneg (d1.transpose.mulVec x))).mp h.symm
        exact ⟨dotProduct_self_eq_zero.mp hz.1, dotProduct_self_eq_zero.mp hz.2⟩
      · rintro ⟨h0, h1⟩
        rw [laplacian1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          h0, h1, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    · intro hd u y
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hd, Matrix.zero_mulVec, dotProduct_zero]
