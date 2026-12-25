import OMAStatements.S_mo_286969
import Mathlib

open OMA.S_mo_286969

theorem OMA.solution : type_of% @OMA.S_mo_286969.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Derivative of G^T G = 1 gives skew-symmetry and vanishing quadratic form
    intro n g g' t G horth hGt hd
    have hskew : g'.transpose * g + g.transpose * g' = 0 := by
      ext i j
      have hconst : (fun s : ℝ => ((G s).transpose * G s) i j) =
          fun _ : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j :=
        funext fun s => congr_fun (congr_fun (horth s) i) j
      have hsum : HasDerivAt (fun s : ℝ => ∑ k : Fin n, G s k i * G s k j)
          (∑ k : Fin n, (g' k i * g k j + g k i * g' k j)) t := by
        have := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hd k i).fun_mul (hd k j)
        simpa [hGt] using this
      have hzero : HasDerivAt (fun s : ℝ => ∑ k : Fin n, G s k i * G s k j) 0 t := by
        have heq : (fun s : ℝ => ∑ k : Fin n, G s k i * G s k j) =
            fun _ : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
          funext s
          have := congr_fun (congr_fun (horth s) i) j
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
        rw [heq]; exact hasDerivAt_const t _
      have heq0 := hsum.unique hzero
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.zero_apply, ← Finset.sum_add_distrib]
      exact heq0
    refine ⟨hskew, fun v => ?_⟩
    set Ω := g'.transpose * g
    have hΩt : Ω.transpose = -Ω := by
      have ht : Ω.transpose = g.transpose * g' := by
        dsimp only [Ω]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [ht]
      exact eq_neg_of_add_eq_zero_right hskew
    have hsym : dotProduct (Ω.mulVec v) v = -dotProduct (Ω.mulVec v) v := by
      calc dotProduct (Ω.mulVec v) v
          = dotProduct v (Ω.transpose.mulVec v) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = dotProduct v ((-Ω).mulVec v) := by rw [hΩt]
        _ = -dotProduct (Ω.mulVec v) v := by rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm]
    linarith
  · -- (2) Block no-twist characterization
    intro p q A B D
    dsimp only
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · ext i j
        have := congr_fun (h1 (Pi.single j 1)) (Sum.inl i)
        simpa [Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Pi.single_apply] using this
      · ext i j
        have := congr_fun (h2 (Pi.single j 1)) (Sum.inr i)
        simpa [Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Pi.single_apply] using this
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun u => ?_, fun w => ?_⟩
      · ext x; cases x with
        | inl i => simp [Matrix.mulVec, dotProduct]
        | inr j => simp [Matrix.mulVec, dotProduct]
      · ext x; cases x with
        | inl i => simp [Matrix.mulVec, dotProduct]
        | inr j => simp [Matrix.mulVec, dotProduct]
  · -- (3) Orthogonal matrix preserves Euclidean norm squared
    intro n g v horth
    have hdot : dotProduct (g.mulVec v) (g.mulVec v) = dotProduct v v := by
      calc dotProduct (g.mulVec v) (g.mulVec v)
          = dotProduct v (g.transpose.mulVec (g.mulVec v)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = dotProduct v ((g.transpose * g).mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct v v := by rw [horth, Matrix.one_mulVec]
    have hsum : ∀ w : Fin n → ℝ, matNormSq w = dotProduct w w := fun w => by
      simp [matNormSq, dotProduct, sq]
    rw [hsum, hsum, hdot]
  · -- (4) Concrete 2D circle rolling on a line
    intro R t
    dsimp only
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have horth : (Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]).transpose *
        Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      · nlinarith
      · ring
      · ring
      · nlinarith
    have hdet : (Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]).det = 1 := by
      rw [Matrix.det_fin_two]; simp; nlinarith
    have hd1_0 : deriv (fun s : ℝ => R * Real.sin s) t = R * Real.cos t :=
      ((Real.hasDerivAt_sin t).const_mul R).deriv
    have hd1_1 : deriv (fun s : ℝ => R * (1 - Real.cos s)) t = R * Real.sin t := by
      have h := (((Real.hasDerivAt_cos t).const_sub 1).const_mul R)
      have hv : R * -(-Real.sin t) = R * Real.sin t := by ring
      exact (hv ▸ h).deriv
    have hd2_0 : deriv (fun s : ℝ => R * s) t = R := by
      have h := (hasDerivAt_id' t).const_mul R
      simp [h.deriv]
    have hd2_1 : deriv (fun _ : ℝ => (0 : ℝ)) t = 0 := (hasDerivAt_const t (0 : ℝ)).deriv
    have hvel : (fun i : Fin 2 => deriv (fun s : ℝ => (![R * Real.sin s, R * (1 - Real.cos s)] : Fin 2 → ℝ) i) t) =
        (Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]).mulVec
          (fun i : Fin 2 => deriv (fun s : ℝ => (![R * s, (0 : ℝ)] : Fin 2 → ℝ) i) t) := by
      funext i; fin_cases i
      · change deriv (fun s : ℝ => R * Real.sin s) t =
          (Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]).mulVec
            (fun i : Fin 2 => deriv (fun s : ℝ => (![R * s, (0 : ℝ)] : Fin 2 → ℝ) i) t) 0
        rw [hd1_0]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd2_0, hd2_1]; ring
      · change deriv (fun s : ℝ => R * (1 - Real.cos s)) t =
          (Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]).mulVec
            (fun i : Fin 2 => deriv (fun s : ℝ => (![R * s, (0 : ℝ)] : Fin 2 → ℝ) i) t) 1
        rw [hd1_1]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd2_0, hd2_1]; ring
    have hspd : matNormSq (fun i : Fin 2 => deriv (fun s : ℝ => (![R * Real.sin s, R * (1 - Real.cos s)] : Fin 2 → ℝ) i) t) =
        R ^ 2 := by
      simp only [matNormSq, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, hd1_0, hd1_1]
      linear_combination R ^ 2 * htrig
    exact ⟨horth, hdet, hvel, hspd⟩
