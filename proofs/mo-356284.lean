import OMAStatements.S_mo_356284
import Mathlib.Tactic

open Polynomial Matrix OMA.S_mo_356284

namespace Elimination

lemma action (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    {d : ℕ} (e : Fin d → A) (v : A) (M : Matrix (Fin d) (Fin d) K)
    (h : ∀ j, v * e j = ∑ i, M i j • e i) (p : K[X]) :
    ∀ j, aeval v p * e j = ∑ i, (aeval M p) i j • e i := by
  have hc (a : K) (j : Fin d) :
      aeval v (C a) * e j = ∑ i, (aeval M (C a)) i j • e i := by
    simp [algebraMap_matrix_apply, apply_ite (algebraMap K A), ite_mul, Algebra.smul_def]
  induction p using Polynomial.induction_on
  · exact hc _
  · intro j
    simp only [map_add, add_mul, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    grind
  · rename_i a n ih
    intro j
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval M), aeval_X, aeval_X, mul_assoc, h, Finset.mul_sum]
    simp only [mul_smul_comm, ih, Finset.smul_sum, Matrix.mul_apply,
      Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm (M _ _) ((aeval M _) _ _)]

lemma combine {R : Type} [CommRing R] {d : ℕ} (hd : 0 < d)
    (T : Matrix (Fin d) (Fin d) R) :
    ∑ i, C (T.adjugate ⟨0, hd⟩ i) * (∑ j, C (T i j) * X ^ j.val) = C T.det := by
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, adjugate_mul,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    apply_ite C, map_zero, ite_mul, zero_mul]
  simp

lemma expansion {R : Type} [CommRing R] (p : R[X]) (k d : ℕ)
    (h : p.natDegree + k < d) :
    (∑ j : Fin d, C (if k ≤ j.val then p.coeff (j.val - k) else 0) * X ^ j.val) =
      p * X ^ k := by
  have hd : (p * X ^ k).natDegree < d :=
    lt_of_le_of_lt (natDegree_mul_le_of_le le_rfl (natDegree_X_pow_le k)) h
  have he := (p * X ^ k).as_sum_range_C_mul_X_pow' hd
  rw [← Fin.sum_univ_eq_sum_range] at he
  simpa only [coeff_mul_X_pow'] using he.symm

lemma bezout {R : Type} [CommRing R] (m n : ℕ) (hd : 0 < m + n)
    (P Q : R[X]) (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) :
    ∃ A B : R[X], A * P + B * Q = C (sylvesterResultant m n P Q) := by
  let T := sylvesterMatrix m n P Q
  let u := fun i => C (T.adjugate ⟨0, hd⟩ i)
  refine ⟨∑ i : Fin (m+n), if i.val < n then u i * X ^ i.val else 0,
    ∑ i : Fin (m+n), if i.val < n then 0 else u i * X ^ (i.val - n), ?_⟩
  change _ = C T.det
  rw [← combine hd T, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < n
  · simp only [u, T, sylvesterMatrix, if_pos hi, zero_mul, add_zero]
    rw [expansion P i.val (m+n) (by omega)]
    ring
  · simp only [u, T, sylvesterMatrix, if_neg hi, zero_mul, zero_add]
    rw [expansion Q (i.val - n) (m+n) (by omega)]
    ring

end Elimination

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_356284.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K A _ _ _ d e c v M hc h
    refine ⟨M.charpoly_monic, ?_⟩
    have hz := Elimination.action K A e v M h M.charpoly
    simp only [aeval_self_charpoly, Matrix.zero_apply, zero_smul, Finset.sum_const_zero] at hz
    rw [← mul_one (aeval v M.charpoly), ← hc, Finset.mul_sum]
    simp [hz]
  · intro R _ m n hd P Q hp hq
    have hb := Elimination.bezout m n hd P Q hp hq
    refine ⟨hb, ?_⟩
    obtain ⟨A, B, he⟩ := hb
    intro S _ φ y hP hQ
    simpa [eval₂_add, eval₂_mul, hP, hQ] using
      congrArg (fun p : R[X] => p.eval₂ φ y) he.symm
  · intro D E _ _ ι d a b binv hi
    suffices h : ∀ v : E, (clearDenomPoly d a b).eval₂ ι v =
        ι (∏ l, b l) * ∑ j, ι (a j) * binv j * v ^ j.val from
      ⟨h, fun v hv => by rw [h, hv, mul_zero]⟩
    intro v
    rw [clearDenomPoly, eval₂_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
      ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j), map_mul, map_mul]
    linear_combination -(ι (a j) * ι (∏ l ∈ Finset.univ.erase j, b l) * v ^ j.val) * hi j
  · intro D _ _ d a b hb ha
    obtain ⟨k, hk⟩ := ha
    intro h
    have he := congrArg (fun p : D[X] => p.coeff k.val) h
    simp only [clearDenomPoly, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at he
    simp [Fin.val_inj] at he
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => hb i) (he.resolve_left hk)
  · intro R _ x y w
    unfold sylvesterResultant
    generalize hT : sylvesterMatrix (R := R) 2 2 _ _ = T
    let U : Matrix (Fin 4) (Fin 4) R := T
    change U.det = _
    rw [det_succ_row_zero]
    simp only [Fin.sum_univ_succ, det_fin_three, submatrix_apply]
    dsimp only [U]
    rw [← hT]
    simp +decide only [Fin.succAbove, ↓reduceIte]
    norm_num [sylvesterMatrix, Fin.val_succ, Fin.val_castSucc, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    ring
  · intro R _ x y z w h hw
    subst w
    linear_combination (z ^ 2 - x * z + y) * h
