import OMAStatements.S_mo_221918
import Mathlib

namespace OMA.S_mo_221918.Proof

open Matrix

private def ones (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun _ _ => 1)

private lemma ones_trace (n : ℕ) : (ones n).trace = (n : ℝ) := by
  simp [ones, Matrix.trace, Matrix.diag]

private lemma ones_transpose (n : ℕ) : (ones n).transpose = ones n := by
  ext i j
  simp [ones]

private lemma ones_mul_ones (n : ℕ) : ones n * ones n = (n : ℝ) • ones n := by
  ext i j
  simp [ones, Matrix.mul_apply]

private lemma ones_pow_succ (n m : ℕ) :
    (ones n) ^ (m + 1) = (n : ℝ) ^ m • ones n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Matrix.smul_mul, ones_mul_ones, smul_smul, ← pow_succ]

private lemma quad_ones_true (n : ℕ) :
    OMA.S_mo_221918.quad (ones n) (fun _ => true) = (n : ℝ) ^ 2 := by
  simp [OMA.S_mo_221918.quad, ones, OMA.S_mo_221918.sign, sq]

private lemma quad_ones_false (n : ℕ) :
    OMA.S_mo_221918.quad (ones n) (fun _ => false) = (n : ℝ) ^ 2 := by
  simp [OMA.S_mo_221918.quad, ones, OMA.S_mo_221918.sign, sq]

end OMA.S_mo_221918.Proof

theorem OMA.solution : type_of% @OMA.S_mo_221918.main := by
  intro k C hk hvalid
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set n : ℕ := 2 * (m + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ n)
  let A := OMA.S_mo_221918.Proof.ones n
  have hA := hvalid n A
  have hAAT : A * A.transpose = (n : ℝ) • A := by
    dsimp [A]
    rw [OMA.S_mo_221918.Proof.ones_transpose, OMA.S_mo_221918.Proof.ones_mul_ones]
  have htrace1 : (A * A.transpose).trace ^ (m + 1) = (n : ℝ) ^ n := by
    rw [hAAT, Matrix.trace_smul, smul_eq_mul, OMA.S_mo_221918.Proof.ones_trace]
    rw [← sq, ← pow_mul]
  have htrace2 : ((A * A.transpose) ^ (m + 1)).trace = (n : ℝ) ^ n := by
    rw [hAAT, smul_pow, OMA.S_mo_221918.Proof.ones_pow_succ, smul_smul]
    rw [Matrix.trace_smul, smul_eq_mul, OMA.S_mo_221918.Proof.ones_trace]
    have hpow : (n : ℝ) ^ (m + 1) * (n : ℝ) ^ m * (n : ℝ) = (n : ℝ) ^ n := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    exact hpow
  let sT : Fin n → Bool := fun _ => true
  let sF : Fin n → Bool := fun _ => false
  have hsne : sT ≠ sF := by
    intro h
    have := congr_fun h ⟨0, by omega⟩
    simp [sT, sF] at this
  have hsub : ({sT, sF} : Finset (Fin n → Bool)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le :
      (∑ s ∈ ({sT, sF} : Finset (Fin n → Bool)),
          |OMA.S_mo_221918.quad A s - A.trace| ^ n) ≤
        ∑ s : Fin n → Bool, |OMA.S_mo_221918.quad A s - A.trace| ^ n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro s _ _
    positivity
  rw [Finset.sum_pair hsne] at hsum_le
  have hquad_abs (b : Bool) (hb : OMA.S_mo_221918.quad A (fun _ => b) = (n : ℝ) ^ 2) :
      |OMA.S_mo_221918.quad A (fun _ => b) - A.trace| = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [hb, OMA.S_mo_221918.Proof.ones_trace]
    have hsq : (n : ℝ) ^ 2 - (n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by ring
    rw [hsq, abs_of_nonneg]
    nlinarith
  have hT : |OMA.S_mo_221918.quad A sT - A.trace| = (n : ℝ) * ((n : ℝ) - 1) :=
    hquad_abs true (OMA.S_mo_221918.Proof.quad_ones_true n)
  have hF : |OMA.S_mo_221918.quad A sF - A.trace| = (n : ℝ) * ((n : ℝ) - 1) :=
    hquad_abs false (OMA.S_mo_221918.Proof.quad_ones_false n)
  rw [hT, hF, mul_pow, ← two_mul] at hsum_le
  have hcombined :
      2 * ((n : ℝ) ^ n * ((n : ℝ) - 1) ^ n) ≤
        (2 : ℝ) ^ n * C * ((n : ℝ) ^ n + (n : ℝ) ^ n) := by
    calc 2 * ((n : ℝ) ^ n * ((n : ℝ) - 1) ^ n)
        ≤ ∑ s : Fin n → Bool, |OMA.S_mo_221918.quad A s - A.trace| ^ n := hsum_le
      _ ≤ (2 : ℝ) ^ n * C * ((A * A.transpose).trace ^ (m + 1) +
            ((A * A.transpose) ^ (m + 1)).trace) := hA
      _ = (2 : ℝ) ^ n * C * ((n : ℝ) ^ n + (n : ℝ) ^ n) := by
            rw [htrace1, htrace2]
  have hpos : (0 : ℝ) < 2 * (n : ℝ) ^ n := by positivity
  have hrearr :
      (2 * (n : ℝ) ^ n) * ((n : ℝ) - 1) ^ n ≤
        (2 * (n : ℝ) ^ n) * ((2 : ℝ) ^ n * C) := by
    linarith [hcombined]
  exact le_of_mul_le_mul_left hrearr hpos
