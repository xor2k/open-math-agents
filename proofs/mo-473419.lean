import OMAStatements.S_mo_473419
import Mathlib.Tactic.NoncommRing

namespace OMA.S_mo_473419.Solution

open OMA.S_mo_473419

private lemma koszulSign_eq_one_or_neg_one (n : ℤ) :
    koszulSign n = 1 ∨ koszulSign n = -1 := by
  unfold koszulSign
  split_ifs <;> simp

private lemma koszulSign_add (m n : ℤ) :
    koszulSign (m + n) = koszulSign m * koszulSign n := by
  unfold koszulSign
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
  rcases Int.emod_two_eq_zero_or_one n with hn | hn <;>
  simp [Int.add_emod, hm, hn]

private lemma map_koszulSign_mul {A : Type} [Ring A] (d : A →+ A) (n : ℤ) (x : A) :
    d ((koszulSign n : A) * x) = (koszulSign n : A) * d x := by
  rcases koszulSign_eq_one_or_neg_one n with h | h <;> simp [h]

private lemma graded_skew {A : Type} [Ring A] (m n : ℤ) (a b : A) :
    gradedComm n m b a = -((koszulSign (m * n) : A) * gradedComm m n a b) := by
  unfold gradedComm
  rw [mul_comm n m]
  rcases koszulSign_eq_one_or_neg_one (m * n) with h | h
  · simp [h]
  · simp [h]
    abel

private lemma graded_jacobi {A : Type} [Ring A] (m n p : ℤ) (a b c : A) :
    (koszulSign (m * p) : A) * gradedComm m (n + p) a (gradedComm n p b c) +
    (koszulSign (n * m) : A) * gradedComm n (p + m) b (gradedComm p m c a) +
    (koszulSign (p * n) : A) * gradedComm p (m + n) c (gradedComm m n a b) = 0 := by
  unfold gradedComm
  rw [mul_add m n p, mul_add n p m, mul_add p m n]
  rw [koszulSign_add, koszulSign_add, koszulSign_add]
  rw [mul_comm p m, mul_comm m n, mul_comm p n]
  rcases koszulSign_eq_one_or_neg_one (n * m) with h1 | h1 <;>
  rcases koszulSign_eq_one_or_neg_one (n * p) with h2 | h2 <;>
  rcases koszulSign_eq_one_or_neg_one (m * p) with h3 | h3 <;>
  simp [h1, h2, h3] <;> noncomm_ring

private lemma graded_leibniz {A : Type} [Ring A] (P : ℤ → A → Prop) (d : A →+ A)
    (hLeibniz : ∀ (m : ℤ) (a b : A), P m a → d (a * b) = d a * b + (koszulSign m : A) * (a * d b))
    (m n : ℤ) (a b : A) (hPa : P m a) (hPb : P n b) :
    d (gradedComm m n a b) =
      gradedComm (m + 1) n (d a) b + (koszulSign m : A) * gradedComm m (n + 1) a (d b) := by
  unfold gradedComm
  rw [map_sub, map_koszulSign_mul, hLeibniz m a b hPa, hLeibniz n b a hPb]
  rw [show (m + 1) * n = m * n + n from by rw [add_mul, one_mul]]
  rw [show m * (n + 1) = m * n + m from by rw [mul_add, mul_one]]
  rw [koszulSign_add, koszulSign_add]
  rcases koszulSign_eq_one_or_neg_one m with hm | hm <;>
  rcases koszulSign_eq_one_or_neg_one n with hn | hn <;>
  rcases koszulSign_eq_one_or_neg_one (m * n) with hmn | hmn <;>
  (simp [hm, hn, hmn]; try abel)

end OMA.S_mo_473419.Solution

theorem OMA.solution : type_of% @OMA.S_mo_473419.main := by
  intro k A _ _ _ h2 P d hLeibniz
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_473419.Solution.graded_skew
  · exact OMA.S_mo_473419.Solution.graded_jacobi
  · exact OMA.S_mo_473419.Solution.graded_leibniz P d hLeibniz
  · intro ξ
    have hcomm : OMA.S_mo_473419.gradedComm 1 1 ξ ξ = (2 : A) * (ξ * ξ) := by
      unfold OMA.S_mo_473419.gradedComm OMA.S_mo_473419.koszulSign
      simp [two_mul]
    refine ⟨hcomm, ?_⟩
    rw [hcomm]
    have hsmul : (2 : k)⁻¹ • ((2 : A) * (ξ * ξ)) = ξ * ξ := by
      rw [two_mul, ← two_smul k (ξ * ξ), smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [hsmul]
