import OMAStatements.S_mo_147243
import Mathlib

open OMA.S_mo_147243 Polynomial

namespace HThree

def mat (A : Mat3Z) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![A.a11, A.a12, A.a13; A.a21, A.a22, A.a23; A.a31, A.a32, A.a33]

lemma mat_one : mat Mat3Z.one = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mat, Mat3Z.one, Matrix.one_apply]

lemma mat_mul (A B : Mat3Z) : mat (A.mul B) = mat A * mat B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Mat3Z.mul, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

lemma obstruction (A : Mat3Z) (h : A.pow 5 = Mat3Z.one) : A = Mat3Z.one := by
  have hp (n : ℕ) : mat (A.pow n) = mat A ^ n := by
    induction n with
    | zero => rw [Mat3Z.pow, mat_one, pow_zero]
    | succ n ih => rw [Mat3Z.pow, mat_mul, ih, pow_succ]
  have h5 : mat A ^ 5 = 1 := by rw [← hp, h, mat_one]
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : IsCoprime (cyclotomic 5 ℚ) (minpoly ℚ (mat A)) := by
    apply (cyclotomic.irreducible_rat (by decide : 0 < 5)).coprime_iff_not_dvd.mpr
    intro hd
    have hl := natDegree_le_of_dvd (hd.trans (mat A).minpoly_dvd_charpoly)
      (mat A).charpoly_monic.ne_zero
    rw [natDegree_cyclotomic, Nat.totient_prime (by decide : Nat.Prime 5),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hl
    exact absurd hl (by decide)
  have hd : minpoly ℚ (mat A) ∣ X - 1 := by
    apply hc.symm.dvd_of_dvd_mul_left
    rw [cyclotomic_prime_mul_X_sub_one]
    apply minpoly.dvd
    simp [h5]
  have he := aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℚ (mat A))
  have hm : mat A = mat Mat3Z.one := by
    rw [mat_one]
    simpa [sub_eq_zero] using he
  cases A
  simp [mat, Mat3Z.one] at hm
  simp_all [Mat3Z.one]

lemma eval_mul (p : ℕ → ℤ) (m D : ℕ) (x : ℤ)
    (hs : ∀ k, D < k → p k = 0) :
    polyEval (mulOnePlusMonomial m p) (m + D) x =
      polyEval p D x * (1 + x ^ m) := by
  have below (n : ℕ) (hn : n < m) :
      polyEval (mulOnePlusMonomial m p) n x = polyEval p n x := by
    induction n with
    | zero => simp [polyEval, mulOnePlusMonomial, Nat.not_le.mpr hn]
    | succ n ih =>
      rw [polyEval, polyEval, ih (by omega)]
      simp [mulOnePlusMonomial, Nat.not_le.mpr hn]
  have shift (n : ℕ) :
      polyEval (mulOnePlusMonomial m p) (m + n) x =
        polyEval p (m + n) x + polyEval p n x * x ^ m := by
    induction n with
    | zero =>
      cases m with
      | zero => simp [polyEval, mulOnePlusMonomial]
      | succ m =>
        simp only [Nat.add_zero, polyEval, below m (by omega)]
        simp [mulOnePlusMonomial] <;> ring
    | succ n ih =>
      rw [← Nat.add_assoc]
      simp only [polyEval, ih]
      rw [mulOnePlusMonomial, if_pos (by omega), show m + n + 1 - m = n + 1 by omega,
        add_assoc m n 1, pow_add]
      ring
  have stable (n : ℕ) : polyEval p (n + D) x = polyEval p D x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add, polyEval, ih, hs _ (by omega)]
      ring
  rw [shift, stable, mul_add, mul_one]

lemma support (ds : List ℕ) (k : ℕ) (hk : poincareDim ds < k) :
    poincarePoly ds k = 0 := by
  induction ds generalizing k with
  | nil => simp [poincarePoly, show k ≠ 0 by omega]
  | cons d ds ih =>
    rw [poincareDim] at hk
    rw [poincarePoly, mulOnePlusMonomial, ih k (by omega), if_pos (by omega),
      ih _ (by omega), add_zero]

lemma dual (ds : List ℕ) (k : ℕ) (hk : k ≤ poincareDim ds) :
    poincarePoly ds k = poincarePoly ds (poincareDim ds - k) := by
  induction ds generalizing k with
  | nil => simp [poincareDim] at hk; subst k; rfl
  | cons d ds ih =>
    rw [poincareDim] at hk
    rw [poincareDim, poincarePoly, mulOnePlusMonomial, mulOnePlusMonomial, add_comm]
    congr 1
    · split
      · exact (ih _ (by omega) |>.trans (congrArg (poincarePoly ds)
          (show poincareDim ds - (k - (2 * d - 1)) = 2 * d - 1 + poincareDim ds - k by omega)))
      · exact (support ds _ (by omega)).symm
    · split
      · rw [ih k (by omega)]
        congr 1
        omega
      · exact support ds _ (by omega)

end HThree

open HThree

theorem OMA.solution : type_of% @OMA.S_mo_147243.main := by
  refine ⟨obstruction, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · intro G e op f he hf inj g hg
    apply inj
    rw [he]
    apply obstruction
    have hu : Mat3Z.one.mul (f g) = f g := by
      simp [Mat3Z.one, Mat3Z.mul]
    have h := congrArg f hg
    simp only [hf, he] at h
    simpa only [Mat3Z.pow, hu] using h
  · refine ⟨⟨ZPhi.one, ZPhi.zero, ZPhi.zero, ZPhi.zero, ZPhi.zero, ⟨-1, 0⟩,
      ZPhi.zero, ZPhi.one, ⟨-1, 1⟩⟩, ?_, ?_, ?_⟩
    · rfl
    · intro h
      have hh := congrArg (fun M : Mat3Phi => M.a22.re) h
      exact absurd hh (by decide)
    · rfl
  · intro ds pos
    induction ds with
    | nil =>
      exact ⟨rfl, rfl, rfl, support [], dual [], rfl, fun h => (h rfl).elim⟩
    | cons d ds ih =>
      have hd := pos d (by simp)
      obtain ⟨dim, c, _, hs, _, ev, _⟩ := ih (fun a ha => pos a (by simp [ha]))
      have c0 : poincarePoly (d :: ds) 0 = 1 := by
        rw [poincarePoly, mulOnePlusMonomial, if_neg (by omega), c, add_zero]
      refine ⟨?_, c0, ?_, support _, dual _, ?_, ?_⟩
      · rw [poincareDim, List.length_cons, reflectionCount]
        omega
      · rw [dual _ _ le_rfl, Nat.sub_self, c0]
      · rw [poincarePoly, poincareDim, eval_mul _ _ _ _ hs, ev, List.length_cons, pow_succ]
        norm_num
      · intro _
        rw [poincarePoly, poincareDim, eval_mul _ _ _ _ hs,
          show 2 * d - 1 = 2 * (d - 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
  · intro k
    by_cases hk : k ≤ 33
    · interval_cases k <;> decide
    · rw [support _ _ (by change 33 < k; omega), if_neg (by omega)]
