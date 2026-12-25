import OMAStatements.S_mo_403931

open OMA.S_mo_403931

namespace OMA.P_mo_403931

theorem energy {n : ℕ} (U : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ)
    (q p : ℝ → Fin n → ℝ) (hU : ∀ x, HasFDerivAt U (dotCLM (g x)) x)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-g (q t)) t)
    (t : ℝ) :
    U (q t) + (1 / 2 : ℝ) * ∑ i : Fin n, (p t i) ^ 2 =
      U (q 0) + (1 / 2 : ℝ) * ∑ i : Fin n, (p 0 i) ^ 2 := by
  have hderiv (s : ℝ) :
      HasDerivAt (fun r => U (q r) + (1 / 2 : ℝ) * ∑ i : Fin n, (p r i) ^ 2) 0 s := by
    have hpotential : HasDerivAt (fun r => U (q r))
        (∑ i : Fin n, g (q s) i * p s i) s := by
      simpa [dotCLM, Function.comp_def] using (hU (q s)).comp_hasDerivAt s (hq s)
    have hcoord (i : Fin n) : HasDerivAt (fun r => p r i) (-g (q s) i) s := by
      let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
      simpa [proj, Function.comp_def] using proj.hasFDerivAt.comp_hasDerivAt s (hp s)
    have hsum : HasDerivAt (fun r => ∑ i : Fin n, (p r i) ^ 2)
        (∑ i : Fin n, (-2 : ℝ) * (g (q s) i * p s i)) s := by
      apply HasDerivAt.fun_sum
      intro i _
      have hcoef : (-2 : ℝ) * (g (q s) i * p s i) =
          (2 : ℝ) * (p s i) ^ (2 - 1 : ℕ) * (-g (q s) i) := by ring
      rw [hcoef]
      exact (hcoord i).fun_pow 2
    have hz : (∑ i : Fin n, g (q s) i * p s i) +
        (1 / 2 : ℝ) * (∑ i : Fin n, (-2 : ℝ) * (g (q s) i * p s i)) = 0 := by
      rw [← Finset.mul_sum]
      ring
    have hd := hpotential.fun_add (hsum.const_mul (1 / 2 : ℝ))
    rw [hz] at hd
    exact hd
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0

theorem kick_flip {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (h : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    kick g h (momFlip (kick g h z)) = momFlip z := by
  rcases z with ⟨q, p⟩
  change (q, -(p - h • g q) - h • g q) = (q, -p)
  congr 1
  abel

theorem drift_flip {n : ℕ} (ε : ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    drift ε (momFlip (drift ε z)) = momFlip z := by
  rcases z with ⟨q, p⟩
  change (q + ε • p + ε • (-p), -p) = (q, -p)
  congr 1
  rw [smul_neg, add_neg_cancel_right]

theorem reverse_steps {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (ε : ℝ)
    (L : ℕ) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    momFlip ((leapfrog g ε)^[L] (momFlip ((leapfrog g ε)^[L] z))) = z := by
  have hstep (w : (Fin n → ℝ) × (Fin n → ℝ)) :
      leapfrog g ε (momFlip (leapfrog g ε w)) = momFlip w := by
    unfold leapfrog
    rw [kick_flip, drift_flip, kick_flip]
  induction L with
  | zero => simp [momFlip]
  | succ L ih =>
    rw [Function.iterate_succ_apply (leapfrog g ε) L
      (momFlip ((leapfrog g ε)^[L.succ] z)),
      Function.iterate_succ_apply' (leapfrog g ε) L z, hstep]
    exact ih

theorem symplectic_mul {n : ℕ} (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hA : A.transpose * stdJ n * A = stdJ n)
    (hB : B.transpose * stdJ n * B = stdJ n) :
    (A * B).transpose * stdJ n * (A * B) = stdJ n := by
  calc
    (A * B).transpose * stdJ n * (A * B) = B.transpose * (A.transpose * stdJ n * A) * B := by
      simp only [Matrix.transpose_mul, mul_assoc]
    _ = stdJ n := by rw [hA, hB]

theorem kick_symplectic {n : ℕ} (h : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.transpose = H) :
    (kickMat h H).transpose * stdJ n * kickMat h H = stdJ n := by
  simp [kickMat, stdJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hH]

theorem drift_symplectic (n : ℕ) (ε : ℝ) :
    (driftMat n ε).transpose * stdJ n * driftMat n ε = stdJ n := by
  simp [driftMat, stdJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

theorem kick_det {n : ℕ} (h : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    (kickMat h H).det = 1 := by
  simp [kickMat, Matrix.det_fromBlocks_zero₁₂]

theorem drift_det (n : ℕ) (ε : ℝ) : (driftMat n ε).det = 1 := by
  simp [driftMat, Matrix.det_fromBlocks_zero₂₁]

end OMA.P_mo_403931

open OMA.P_mo_403931

theorem OMA.solution : type_of% @OMA.S_mo_403931.main := by
  refine ⟨fun _ => energy, fun _ => reverse_steps, ?_, ?_⟩
  · intro n ε H₁ H₂ h₁ h₂
    dsimp only
    unfold leapfrogMat
    exact ⟨symplectic_mul _ _ (symplectic_mul _ _ (kick_symplectic _ _ h₂)
      (drift_symplectic _ _)) (kick_symplectic _ _ h₁),
      by simp only [Matrix.det_mul, kick_det, drift_det, mul_one]⟩
  · intro X H T hT x
    unfold mhAccept
    rw [hT x, mul_min_of_nonneg _ _ (Real.exp_nonneg _),
      mul_min_of_nonneg _ _ (Real.exp_nonneg _)]
    simp only [mul_one, ← Real.exp_add]
    rw [show -H x + (H x - H (T x)) = -H (T x) by ring,
      show -H (T x) + (H (T x) - H x) = -H x by ring, min_comm]
