import OMAStatements.S_mo_435953
import Mathlib.Tactic

namespace OMA.S_mo_435953_proof

open OMA.S_mo_435953

private lemma inner_neg_right (G : FourDimGaugeComplex) (a b : G.Omega2) :
    G.inner2 a (G.neg2 b) = -G.inner2 a b := by
  rw [G.inner2_comm, G.inner2_neg_left, G.inner2_comm]

private lemma inner_add_right (G : FourDimGaugeComplex) (a b c : G.Omega2) :
    G.inner2 a (G.add2 b c) = G.inner2 a b + G.inner2 a c := by
  rw [G.inner2_comm, G.inner2_add_left, G.inner2_comm a b, G.inner2_comm a c]

private lemma inner_smul_right (G : FourDimGaugeComplex) (r : ℝ) (a b : G.Omega2) :
    G.inner2 a (G.smul2 r b) = r * G.inner2 a b := by
  rw [G.inner2_comm, G.inner2_smul_left, G.inner2_comm]

private lemma gauge_identities (G : FourDimGaugeComplex) (Ψ : G.Omega2)
    (hΨ : G.star2 Ψ = G.neg2 Ψ) :
    let a := G.d1 (dStar2 G Ψ)
    let b := dStar3 G (G.d2 Ψ)
    b = G.neg2 (G.star2 a) ∧
    projMinus G a = G.smul2 (1 / 2 : ℝ) (G.add2 a b) ∧
    projPlus G a = G.smul2 (1 / 2 : ℝ) (G.add2 a (G.neg2 b)) ∧
    G.inner2 (projPlus G a) (projPlus G a) - G.inner2 (projMinus G a) (projMinus G a) =
      -G.inner2 a b := by
  dsimp only
  have hd : dStar2 G Ψ = G.star3 (G.d2 Ψ) := by
    simp [dStar2, hΨ, G.d2_neg, G.star3_neg, G.neg1_neg1]
  have hb : dStar3 G (G.d2 Ψ) = G.neg2 (G.star2 (G.d1 (dStar2 G Ψ))) := by
    rw [dStar3, hd]
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [projMinus, hb]
  · rw [projPlus, hb, G.neg2_neg2]
  · rw [hb]
    set a := G.d1 (dStar2 G Ψ)
    simp only [projPlus, projMinus, G.inner2_smul_left, inner_smul_right,
      G.inner2_add_left, inner_add_right, G.inner2_neg_left, inner_neg_right, G.inner2_star2]
    rw [G.inner2_comm (G.star2 a) a]
    ring

set_option maxHeartbeats 4000000 in
private lemma basis_identities :
    hodgeStar2Mat * sdBasisMat = sdBasisMat ∧
    hodgeStar2Mat * asdBasisMat = -asdBasisMat ∧
    sdBasisMat.transpose * sdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    asdBasisMat.transpose * asdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    sdBasisMat.transpose * asdBasisMat = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [hodgeStar2Mat, sdBasisMat, asdBasisMat, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_six]

private def minusCoords (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![-ξ 1, -ξ 2, -ξ 3;
      ξ 0, -ξ 3,  ξ 2;
      ξ 3,  ξ 0, -ξ 1;
     -ξ 2,  ξ 1,  ξ 0]

private def plusCoords (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![-ξ 1, -ξ 2, -ξ 3;
      ξ 0,  ξ 3, -ξ 2;
     -ξ 3,  ξ 0,  ξ 1;
      ξ 2, -ξ 1,  ξ 0]

set_option maxHeartbeats 2000000 in
private lemma minusCoords_eq (ξ : Fin 4 → ℝ) :
    (extSymbolMat ξ).transpose * asdBasisMat = minusCoords ξ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, extSymbolMat, asdBasisMat, minusCoords]

set_option maxHeartbeats 2000000 in
private lemma plusCoords_eq (ξ : Fin 4 → ℝ) :
    (extSymbolMat ξ).transpose * sdBasisMat = plusCoords ξ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, extSymbolMat, sdBasisMat, plusCoords]

private lemma basis_symbol (ξ : Fin 4 → ℝ) (A B : Matrix (Fin 6) (Fin 3) ℝ) :
    A.transpose * (extSymbolMat ξ * (extSymbolMat ξ).transpose) * B =
      ((extSymbolMat ξ).transpose * A).transpose * ((extSymbolMat ξ).transpose * B) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc A.transpose, Matrix.mul_assoc (A.transpose * extSymbolMat ξ)]

private noncomputable def crossMat (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(a^2 + b^2 - c^2 - d^2) / 2, b*c - a*d, b*d + a*c;
     b*c + a*d, (a^2 + c^2 - b^2 - d^2) / 2, c*d - a*b;
     b*d - a*c, c*d + a*b, (a^2 + d^2 - b^2 - c^2) / 2]

set_option maxHeartbeats 2000000 in
private lemma cross_eq (ξ : Fin 4 → ℝ) :
    sigmaPlusMinus ξ = crossMat (ξ 0) (ξ 1) (ξ 2) (ξ 3) := by
  rw [sigmaPlusMinus, basis_symbol, plusCoords_eq, minusCoords_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, plusCoords, minusCoords, crossMat] <;> ring

set_option maxHeartbeats 2000000 in
private lemma symbol_identities (ξ : Fin 4 → ℝ) :
    sigmaMinusMinus ξ = ((1 / 2 : ℝ) * normSq4 ξ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (sigmaPlusMinus ξ).transpose * sigmaPlusMinus ξ =
      ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    sigmaPlusMinus ξ * (sigmaPlusMinus ξ).transpose =
      ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · rw [sigmaMinusMinus, basis_symbol, minusCoords_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, minusCoords, normSq4] <;> ring
  · rw [cross_eq]
    constructor <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, crossMat, normSq4] <;> ring

private lemma no_fixed_symbol :
    ¬ ∃ L : Matrix (Fin 3) (Fin 3) ℝ, ∀ ξ : Fin 4 → ℝ,
      sigmaPlusMinus ξ = normSq4 ξ • L := by
  rintro ⟨L, hL⟩
  let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let e1 : Fin 4 → ℝ := ![0, 1, 0, 0]
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) (hL e0)
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) (hL e1)
  have hn0 : normSq4 e0 = 1 := by
    change (1 : ℝ)^2 + 0^2 + 0^2 + 0^2 = 1
    norm_num
  have hn1 : normSq4 e1 = 1 := by
    change (0 : ℝ)^2 + 1^2 + 0^2 + 0^2 = 1
    norm_num
  rw [hn0, one_smul, cross_eq] at h0
  rw [hn1, one_smul, cross_eq] at h1
  change ((1 : ℝ)^2 + 0^2 - 0^2 - 0^2) / 2 = L 1 1 at h0
  change ((0 : ℝ)^2 + 0^2 - 1^2 - 0^2) / 2 = L 1 1 at h1
  linarith

end OMA.S_mo_435953_proof

theorem OMA.solution : type_of% @OMA.S_mo_435953.main :=
  ⟨OMA.S_mo_435953_proof.gauge_identities, OMA.S_mo_435953_proof.basis_identities,
    OMA.S_mo_435953_proof.symbol_identities, OMA.S_mo_435953_proof.no_fixed_symbol⟩
