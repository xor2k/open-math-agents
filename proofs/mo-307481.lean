import OMAStatements.S_mo_307481
import Mathlib

open OMA.S_mo_307481 Matrix Module
namespace Inc
variable {K : Type} [Field K] [NeZero (2 : K)]

omit [NeZero (2 : K)] in
lemma flipEntry (A : Skew6 K) (i j : Fin 6) : A.val j i = -A.val i j :=
  congrArg (fun M : Matrix (Fin 6) (Fin 6) K => M i j) (show A.val.transpose = -A.val from A.property)

lemma diagZero (A : Skew6 K) (i : Fin 6) : A.val i i = 0 := by
  apply (mul_eq_zero.mp (show (2 : K) * A.val i i = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact flipEntry A i i)).resolve_left (NeZero.ne _)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma pf (A : Skew6 K) : pfaffian6 A ^ 2 = A.val.det := by
  have lower (i j : Fin 6) (_ : i < j) : A.val j i = -A.val i j := flipEntry A i j
  have same (i j : Fin 6) (e : i = j) : A.val i j = 0 := e ▸ diagZero A i
  simp only [pfaffian6, det_succ_row_zero (n := 5), Fin.sum_univ_six,
    det_succ_row_zero (n := 4), Fin.sum_univ_five, det_succ_row_zero (n := 3),
    Fin.sum_univ_four, det_fin_three, submatrix_apply]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, Fin.ext_iff, diagZero]
  simp (disch := decide) only [lower, same, mul_zero, zero_mul, add_zero, zero_add]
  ring!

lemma swap (A : Skew6 K) (u v : Fin 6 → K) : skewEval A v u = -skewEval A u v := by
  unfold skewEval
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [flipEntry A i j]
  ring

lemma selfZero (A : Skew6 K) (u : Fin 6 → K) : skewEval A u u = 0 := by
  apply (mul_eq_zero.mp (show (2 : K) * skewEval A u u = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact swap A u u)).resolve_left (NeZero.ne _)

lemma pair (A : Skew6 K) (u v : Fin 6 → K) : skewPair A (wedge2 u v) = skewEval A u v := by
  have aux (x y : Fin 6 → K) :
      (∑ i, ∑ j, A.val i j * (x i * y j)) = skewEval A x y := by
    unfold skewEval
    simp_rw [← mul_assoc, mul_comm (A.val _ _) (x _)]
  simp only [skewPair, wedge2, of_apply, mul_sub, Finset.sum_sub_distrib, aux]
  rw [swap A u v, ← mul_sub, sub_neg_eq_add, ← two_mul, inv_mul_cancel_left₀ (NeZero.ne _)]

omit [NeZero (2 : K)] in
lemma dimension (L : Submodule K (Skew6 K)) (h : finrank K (skewPerp L) = 6)
    (u v w z : Fin 6 → K) : 2 ≤ finrank K (incidenceLine L u v w z) := by
  let f (x y : Fin 6 → K) : skewPerp L →ₗ[K] K :=
    { toFun := fun A => skewEval A.val x y
      map_add' := by
        intro A B
        simp [skewEval, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        simp only [skewEval, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm _ c, ← mul_assoc, mul_assoc c, ← Finset.mul_sum] }
  let g := (f u w).prod ((f u z).prod ((f v w).prod (f v z)))
  have le : LinearMap.ker g ≤ incidenceLine L u v w z := by
    intro A ha
    simp [LinearMap.mem_ker, g] at ha
    exact ha
  have r := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(skewPerp L)) (V₂ := K × K × K × K) g
  have b := Submodule.finrank_le (LinearMap.range g)
  simp [finrank_prod] at b
  exact le_trans (by omega : 2 ≤ finrank K (LinearMap.ker g)) (Submodule.finrank_mono le)

omit [NeZero (2 : K)] in
lemma singular (A : Skew6 K) (u v w z : Fin 6 → K)
    (hi : LinearIndependent K ![u,v,w,z])
    (hz : ∀ x ∈ Submodule.span K ({u,v,w,z} : Set (Fin 6 → K)),
      ∀ y ∈ Submodule.span K ({u,v,w,z} : Set (Fin 6 → K)), skewEval A x y = 0) :
    A.val.det = 0 := by
  let W := Submodule.span K ({u,v,w,z} : Set (Fin 6 → K))
  have hr : Set.range ![u,v,w,z] = ({u,v,w,z} : Set (Fin 6 → K)) := by
    ext x
    simp [Matrix.range_cons]
    tauto
  have hw : finrank K W = 4 := by
    unfold W
    rw [← hr, finrank_span_eq_card hi, Fintype.card_fin]
  by_contra h
  have hn : A.val.toBilin'.Nondegenerate :=
    Matrix.nondegenerate_toLinearMap₂'_iff.mpr (Matrix.nondegenerate_iff_det_ne_zero.mpr h)
  have he := LinearMap.BilinForm.finrank_orthogonal hn W
  have le : W ≤ A.val.toBilin'.orthogonal W := by
    intro x hx y hy
    exact (Matrix.toBilin'_apply A.val y x).trans (hz y hy x hx)
  have b := Submodule.finrank_mono le
  rw [he, hw, finrank_pi, Fintype.card_fin] at b
  omega

omit [NeZero (2 : K)] in
lemma extend (A : Skew6 K) (S : Set (Fin 6 → K)) (x : Fin 6 → K)
    (h : ∀ y ∈ S, skewEval A x y = 0) :
    ∀ y ∈ Submodule.span K S, skewEval A x y = 0 := by
  simp_rw [← show ∀ y, A.val.toBilin' x y = skewEval A x y from Matrix.toBilin'_apply A.val x] at h ⊢
  exact show Submodule.span K S ≤ LinearMap.ker (A.val.toBilin' x) from Submodule.span_le.mpr h

end Inc

open Inc

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_307481.main := by
  constructor
  · intro K _ _
    refine ⟨pf, ?_⟩
    intro L hL u v w z hi hu hw
    have autoZero (A : Skew6 K) (h : A ∈ skewPerp L) :
        skewEval A u v = 0 ∧ skewEval A w z = 0 :=
      ⟨(pair A u v).symm.trans (h _ hu), (pair A w z).symm.trans (h _ hw)⟩
    refine ⟨dimension L hL u v w z, autoZero, ?_⟩
    intro A ha
    obtain ⟨huv, hwz⟩ := autoZero A.val A.property
    obtain ⟨huw, huz, hvw, hvz⟩ := ha
    have rev (x y : Fin 6 → K) (h : skewEval A.val x y = 0) : skewEval A.val y x = 0 := by
      rw [Inc.swap, h, neg_zero]
    let S : Set (Fin 6 → K) := {u,v,w,z}
    have base : ∀ x ∈ S, ∀ y ∈ S, skewEval A.val x y = 0 := by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [forall_eq_or_imp, forall_eq, selfZero, huv, hwz, huw, huz, hvw, hvz,
        rev _ _ huv, rev _ _ hwz, rev _ _ huw, rev _ _ huz, rev _ _ hvw, rev _ _ hvz,
        and_self]
    have hz : ∀ x ∈ Submodule.span K S, ∀ y ∈ Submodule.span K S, skewEval A.val x y = 0 := by
      intro x hx
      apply Inc.extend
      intro y hy
      rw [Inc.swap, Inc.extend A.val S y (base y hy) x hx, neg_zero]
    have hd := singular A.val u v w z hi hz
    exact ⟨hz, sq_eq_zero_iff.mp ((pf A.val).trans hd), hd⟩
  · intro H _ Λ
    have h0 : Λ.b Λ.l 0 = 0 := by
      simpa using Λ.b_smul_right 0 Λ.l Λ.l
    dsimp only
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try solve
      | norm_num [bbfQuad, bbfBilinear, fujikiQuartic, excCurvePairing,
          Λ.b_smul_left, Λ.b_smul_right, Λ.l_deg14, h0]
    intro a b ha hb hq
    subst a
    simp only [bbfQuad, bbfBilinear, Λ.b_smul_left, Λ.b_smul_right, Λ.l_deg14] at hq
    have he : b = 5 := by nlinarith
    subst b
    exact ⟨rfl, rfl, rfl⟩
