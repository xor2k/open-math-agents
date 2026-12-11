import OMAStatements.S_mo_285251
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace OMA.S_mo_285251.Proof

private lemma finTwoCases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma part1 (x0 a b t w : ℝ) :
    HasDerivAt (fun w' => gbmCoord x0 a b t w') (b * gbmCoord x0 a b t w) w ∧
    HasDerivAt (fun w' => b * gbmCoord x0 a b t w') (b ^ 2 * gbmCoord x0 a b t w) w ∧
    HasDerivAt (fun t' => gbmCoord x0 a b t' w) ((a - b ^ 2 / 2) * gbmCoord x0 a b t w) t ∧
    (a - b ^ 2 / 2) * gbmCoord x0 a b t w + (1 / 2 : ℝ) * (b ^ 2 * gbmCoord x0 a b t w) =
      a * gbmCoord x0 a b t w := by
  have hw_arg : HasDerivAt (fun w' => (a - b ^ 2 / 2) * t + b * w') b w := by
    simpa using ((hasDerivAt_id w).const_mul b).const_add ((a - b ^ 2 / 2) * t)
  have h1 : HasDerivAt (fun w' => gbmCoord x0 a b t w') (b * gbmCoord x0 a b t w) w := by
    have h := ((Real.hasDerivAt_exp _).comp w hw_arg).const_mul x0
    have heq : b * gbmCoord x0 a b t w =
        x0 * (Real.exp ((a - b ^ 2 / 2) * t + b * w) * b) := by
      unfold gbmCoord
      ring
    rw [heq]
    exact h
  have h2 : HasDerivAt (fun w' => b * gbmCoord x0 a b t w') (b ^ 2 * gbmCoord x0 a b t w) w := by
    rw [sq, mul_assoc]
    exact h1.const_mul b
  have ht_arg : HasDerivAt (fun t' => (a - b ^ 2 / 2) * t' + b * w) (a - b ^ 2 / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (a - b ^ 2 / 2)).add_const (b * w)
  have h3 : HasDerivAt (fun t' => gbmCoord x0 a b t' w) ((a - b ^ 2 / 2) * gbmCoord x0 a b t w) t := by
    have h := ((Real.hasDerivAt_exp _).comp t ht_arg).const_mul x0
    have heq : (a - b ^ 2 / 2) * gbmCoord x0 a b t w =
        x0 * (Real.exp ((a - b ^ 2 / 2) * t + b * w) * (a - b ^ 2 / 2)) := by
      unfold gbmCoord
      ring
    rw [heq]
    exact h
  exact ⟨h1, h2, h3, by ring⟩

private lemma elemMat_mul_self {N : ℕ} (r s : Fin N) :
    elemMat r s * elemMat r s = if r = s then elemMat r r else 0 := by
  ext i j
  simp only [Matrix.mul_apply, elemMat]
  split_ifs with hrs
  · subst hrs
    rw [Finset.sum_eq_single r]
    · by_cases hi : i = r <;> by_cases hj : j = r <;> simp [elemMat, hi, hj]
    · intro k _ hk
      simp [hk]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  · simp only [Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hks : k = s
    · have hkr : s ≠ r := Ne.symm hrs
      simp [hks, hkr]
    · simp [hks]

private lemma part2 (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) :
    (∑ r : Fin N, ∑ s : Fin N, (B r s • elemMat r s) * (B r s • elemMat r s)) =
      Matrix.diagonal (fun i : Fin N => (B i i) ^ 2) := by
  have hterm : ∀ r s : Fin N,
      (B r s • elemMat r s) * (B r s • elemMat r s) =
        if r = s then (B r r ^ 2) • elemMat r r else 0 := by
    intro r s
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, elemMat_mul_self r s]
    split_ifs with hrs
    · subst hrs
      rw [sq]
    · simp
  simp_rw [hterm]
  ext i j
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  have hsum_s : ∀ r : Fin N,
      (∑ s : Fin N, (if r = s then (B r r ^ 2) • elemMat r r else 0) i j) =
        ((B r r ^ 2) • elemMat r r) i j := by
    intro r
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      have hrs : r ≠ s := Ne.symm hs
      simp [hrs]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  simp_rw [hsum_s]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [elemMat]
    · intro r _ hr
      have hir : i ≠ r := Ne.symm hr
      simp [elemMat, hir]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [if_neg hij]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hir : i = r
    · subst hir
      simp [elemMat, Ne.symm hij]
    · simp [elemMat, hir]

private lemma derivExpMul (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (s * c)) (Real.exp (t * c) * c) t := by
  have h : HasDerivAt (fun s : ℝ => s * c) c t := by
    simpa using (hasDerivAt_id t).mul_const c
  exact (Real.hasDerivAt_exp (t * c)).comp t h

private lemma part3 (u v w : ℝ) (huv : u ≠ v) :
    expUT2 u v w 0 = 1 ∧
    ∀ (t : ℝ) (i j : Fin 2),
      HasDerivAt (fun t' => expUT2 u v w t' i j)
        ((matUT2 u v w * expUT2 u v w t) i j) t := by
  constructor
  · ext i j
    rcases finTwoCases i with rfl | rfl <;> rcases finTwoCases j with rfl | rfl <;>
      simp [expUT2]
  · intro t i j
    rcases finTwoCases i with rfl | rfl <;> rcases finTwoCases j with rfl | rfl <;>
      simp [expUT2, matUT2, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa only [mul_comm] using derivExpMul u t
    · have h := (((derivExpMul u t).sub (derivExpMul v t)).const_mul w).div_const (u - v)
      have heq :
          u * (w * (Real.exp (t * u) - Real.exp (t * v)) / (u - v)) + w * Real.exp (t * v) =
            w * (Real.exp (t * u) * u - Real.exp (t * v) * v) / (u - v) := by
        field_simp [sub_ne_zero.mpr huv]
        ring
      rw [heq]
      exact h
    · exact hasDerivAt_const t (0 : ℝ)
    · simpa only [mul_comm] using derivExpMul v t

private lemma part4 (w : ℝ) (hw : w ≠ 0) :
    ∃ d01 : ℝ,
      HasDerivAt (fun u => expUT2 u 0 w 1 0 1) d01 1 ∧
      d01 ≠ (elemMat (0 : Fin 2) 0 * expUT2 1 0 w 1) 0 1 := by
  refine ⟨w, ?_, ?_⟩
  · have hnum := ((Real.hasDerivAt_exp (1 : ℝ)).sub_const 1).const_mul w
    have hdiv := hnum.fun_div (hasDerivAt_id (1 : ℝ)) one_ne_zero
    have h : HasDerivAt (fun u : ℝ => w * (Real.exp u - 1) / u) w 1 := by
      have heq : w * Real.exp 1 - w * (Real.exp 1 - 1) = w := by ring
      simpa [heq] using hdiv
    simpa [expUT2] using h
  · intro heq
    have h1 : w * 1 = w * (Real.exp 1 - 1) := by
      simpa [elemMat, expUT2, Matrix.mul_apply, Fin.sum_univ_two] using heq
    have h2 : (1 : ℝ) = Real.exp 1 - 1 := mul_left_cancel₀ hw h1
    have h3 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith

private lemma part5a (A B C D : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsUpperTri2 A) (hB : IsUpperTri2 B) (hC : IsUpperTri2 C) (hD : IsUpperTri2 D) :
    matComm (matComm A B) (matComm C D) = 0 := by
  change A 1 0 = 0 at hA
  change B 1 0 = 0 at hB
  change C 1 0 = 0 at hC
  change D 1 0 = 0 at hD
  ext i j
  rcases finTwoCases i with rfl | rfl <;> rcases finTwoCases j with rfl | rfl <;>
    simp [matComm, Matrix.mul_apply, Fin.sum_univ_two, hA, hB, hC, hD] <;> ring

private lemma part5b (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsTraceless2 A) :
    ∃ (X1 Y1 X2 Y2 X3 Y3 : Matrix (Fin 2) (Fin 2) ℝ),
      IsTraceless2 X1 ∧ IsTraceless2 Y1 ∧
      IsTraceless2 X2 ∧ IsTraceless2 Y2 ∧
      IsTraceless2 X3 ∧ IsTraceless2 Y3 ∧
      A = matComm X1 Y1 + matComm X2 Y2 + matComm X3 Y3 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := elemMat 0 0 - elemMat 1 1
  let E : Matrix (Fin 2) (Fin 2) ℝ := elemMat 0 1
  let F : Matrix (Fin 2) (Fin 2) ℝ := elemMat 1 0
  refine ⟨A 0 0 • E, F, H, (A 0 1 / 2) • E, H, (-A 1 0 / 2) • F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [IsTraceless2, E, elemMat]
  · simp [IsTraceless2, F, elemMat]
  · simp [IsTraceless2, H, elemMat]
  · simp [IsTraceless2, E, elemMat]
  · simp [IsTraceless2, H, elemMat]
  · simp [IsTraceless2, F, elemMat]
  · have htr : A 0 0 + A 1 1 = 0 := hA
    ext i j
    rcases finTwoCases i with rfl | rfl <;> rcases finTwoCases j with rfl | rfl <;>
      simp [H, E, F, matComm, elemMat, Matrix.mul_apply] <;>
      linarith

end OMA.S_mo_285251.Proof

theorem OMA.solution : type_of% @OMA.S_mo_285251.main :=
  ⟨OMA.S_mo_285251.Proof.part1,
   OMA.S_mo_285251.Proof.part2,
   OMA.S_mo_285251.Proof.part3,
   OMA.S_mo_285251.Proof.part4,
   ⟨OMA.S_mo_285251.Proof.part5a, OMA.S_mo_285251.Proof.part5b⟩⟩
