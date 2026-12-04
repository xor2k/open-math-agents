import OMAStatements.S_arxiv_2609_13346
import Mathlib

open OMA.S_arxiv_2609_13346

lemma trace_dual {d : ℕ} (L K M A γ ξ : Matrix (Fin d) (Fin d) ℂ) :
    (A * (L * ξ + ξ * K - (M * ξ).trace • γ - (M * γ).trace • ξ)).trace =
      ((A * L + K * A - (M * γ).trace • A - (A * γ).trace • M) * ξ).trace := by
  have h1 : (A * (L * ξ)).trace = (A * L * ξ).trace := by
    rw [mul_assoc]
  have h2 : (A * (ξ * K)).trace = (K * A * ξ).trace :=
    calc
      (A * (ξ * K)).trace = (A * ξ * K).trace := by rw [mul_assoc]
      _ = (K * (A * ξ)).trace := Matrix.trace_mul_comm (A * ξ) K
      _ = (K * A * ξ).trace := by rw [mul_assoc]
  have hL :
      (A * (L * ξ + ξ * K - (M * ξ).trace • γ - (M * γ).trace • ξ)).trace =
        (A * (L * ξ)).trace + (A * (ξ * K)).trace -
          (M * ξ).trace * (A * γ).trace -
          (M * γ).trace * (A * ξ).trace := by
    rw [mul_sub, mul_sub, mul_add, mul_smul_comm, mul_smul_comm]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hR :
      ((A * L + K * A - (M * γ).trace • A - (A * γ).trace • M) * ξ).trace =
        (A * L * ξ).trace + (K * A * ξ).trace -
          (M * γ).trace * (A * ξ).trace -
          (A * γ).trace * (M * ξ).trace := by
    rw [sub_mul, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [hL, hR, h1, h2]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13346.main := by
  intro d _hd L A γ ξ _hγ _htr
  dsimp only [measurementDerivative, measurementAdjoint]
  exact trace_dual L L.conjTranspose (L + L.conjTranspose) A γ ξ
