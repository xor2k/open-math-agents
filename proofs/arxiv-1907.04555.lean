import OMAStatements.S_arxiv_1907_04555

open OMA.S_arxiv_1907_04555
open MeasureTheory Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04555.main := by
  intro Ω ε u g lam C hlam hC hpsd hu hg he hp
  have hpoint (x : EuclideanSpace ℝ (Fin 3)) :
      lam * (g x ⬝ᵥ g x) ≤ g x ⬝ᵥ (ε *ᵥ g x) := by
    have hx := hpsd.dotProduct_mulVec_nonneg (g x)
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      sub_nonneg] using hx
  have henergy :
      lam * (∫ x in Ω, g x ⬝ᵥ g x) ≤ ∫ x in Ω, g x ⬝ᵥ (ε *ᵥ g x) := by
    have h := integral_mono (hg.const_mul lam) he hpoint
    rwa [integral_const_mul] at h
  have hden : 0 < 1 + C := by linarith
  calc
    _ ≤ (lam / (1 + C)) * ((1 + C) * (∫ x in Ω, g x ⬝ᵥ g x)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hp]) (div_nonneg hlam.le hden.le)
    _ = lam * (∫ x in Ω, g x ⬝ᵥ g x) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden)]
    _ ≤ _ := henergy
