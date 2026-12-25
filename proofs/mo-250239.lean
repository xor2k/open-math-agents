import OMAStatements.S_mo_250239
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_250239

lemma sig_sq {d : ℕ} (i : Fin (d + 1)) : sig i * sig i = 1 := by
  unfold sig; split_ifs <;> norm_num

lemma low_dot {d : ℕ} (k : Fin (d + 1) → ℝ) : low k ⬝ᵥ k = mdot k k := rfl

lemma aux1 {d : ℕ} : (diagonal sig * diagonal sig : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact sig_sq i

lemma aux2 {d : ℕ} (k : Fin (d + 1) → ℝ) :
    diagonal sig * vecMulVec k k = vecMulVec (low k) k := by
  ext i j
  simp only [diagonal_mul, vecMulVec_apply, low]
  ring

lemma aux3 {d : ℕ} (k : Fin (d + 1) → ℝ) :
    vecMulVec (low k) (low k) * diagonal sig = vecMulVec (low k) k := by
  ext i j
  simp only [mul_diagonal, vecMulVec_apply, low]
  linear_combination (sig i * k i * k j) * sig_sq j

lemma aux4 {d : ℕ} (k : Fin (d + 1) → ℝ) :
    vecMulVec (low k) (low k) * vecMulVec k k = mdot k k • vecMulVec (low k) k := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, mdot,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [low]; ring

lemma kp {d : ℕ} (ξ : ℝ) (k : Fin (d + 1) → ℝ) (hx : ξ ≠ 0) (hs : mdot k k ≠ 0) :
    kin ξ k * prop ξ k = 1 := by
  unfold kin prop
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, aux1, aux2, aux3, aux4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

end OMA_Helpers

open Matrix OMA.S_mo_250239 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_250239.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k e hk h0 h1
    replace h0 : k 0 * k 0 - k 1 * k 1 = 0 := by
      simpa [mdot, sig, Fin.sum_univ_two, sub_eq_add_neg] using h0
    replace h1 : k 0 * e 0 - k 1 * e 1 = 0 := by
      simpa [mdot, sig, Fin.sum_univ_two, sub_eq_add_neg] using h1
    have hk0 : k 0 ≠ 0 := by
      intro h
      apply hk
      have h2 : k 1 = 0 := by
        rw [h] at h0
        exact mul_self_eq_zero.mp (by linarith)
      funext i; fin_cases i <;> simp [h, h2]
    refine ⟨e 0 / k 0, ?_⟩
    have h3 : (k 1 - k 0) * (k 1 + k 0) = 0 := by linear_combination -h0
    have h4 : e 1 * k 0 = e 0 * k 1 := by
      rcases mul_eq_zero.mp h3 with h | h
      · have h5 : k 1 = k 0 := by linarith
        rw [h5] at h1 ⊢; linear_combination -h1
      · have h5 : k 1 = - k 0 := by linarith
        rw [h5] at h1 ⊢; linear_combination h1
    funext i; fin_cases i
    · simp [hk0]
    · change e 1 = e 0 / k 0 * k 1
      field_simp; linarith
  · refine ⟨![1, 1, 0], ![0, 0, 1], ?_, ?_, ?_, ?_⟩
    · intro h; simpa using congrFun h 0
    · simp [mdot, sig, Fin.sum_univ_three]
    · simp [mdot, sig, Fin.sum_univ_three]
    · intro c h; simpa using congrFun h 2
  · intro d ξ k hx hs
    exact ⟨kp ξ k hx hs, mul_eq_one_comm.mp (kp ξ k hx hs)⟩
  · intro d k
    rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, low_dot]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, low, smul_eq_mul, Pi.zero_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
