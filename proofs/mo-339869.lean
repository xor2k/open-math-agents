import OMAStatements.S_mo_339869
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_339869.main := by
  intro k _ p hp _ F
  have hp2 : 2 ≤ p := hp.out.two_le
  have : CharP (DualNumber k) p :=
    charP_of_injective_algebraMap (algebraMap k (DualNumber k)).injective p
  set e : MvPolynomial (Fin 3) (DualNumber k) := C DualNumber.eps with he_def
  have he : e * e = 0 := by
    rw [he_def, ← C_mul, DualNumber.eps_mul_eps, C_0]
  have hep : e ^ p = 0 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rw [pow_add, pow_two, he, mul_zero]
  have hp0 : p ≠ 0 := by omega
  simp only [F]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_pow_char, add_pow_char, mul_pow, mul_pow, hep]
    linear_combination (X 0 * X 1 ^ p * X 2 ^ p) * he
  · simp [zero_pow hp0]
  · simp
  · intro h
    have hm : ∀ i j : Fin 3, e * X i * X j ^ p =
        monomial (Finsupp.single i 1 + Finsupp.single j p) DualNumber.eps := by
      intro i j
      rw [he_def, mul_assoc, X_pow_eq_monomial, X, monomial_mul, C_mul_monomial, one_mul, mul_one]
    rw [hm, hm] at h
    have h2 := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 p)) h
    simp only [coeff_add, coeff_monomial, coeff_X] at h2
    have n1 : ¬ (Finsupp.single (0 : Fin 3) 1 = Finsupp.single 0 1 + Finsupp.single 1 p) := by
      intro hh
      have := congrArg (fun f => f 1) hh
      simp at this
      omega
    have n2 : ¬ (Finsupp.single (1 : Fin 3) 1 = Finsupp.single 0 1 + Finsupp.single 1 p) := by
      intro hh
      have := congrArg (fun f => f 0) hh
      simp at this
    have n3 : ¬ (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 0 p =
        Finsupp.single 0 1 + Finsupp.single 1 p) := by
      intro hh
      have := congrArg (fun f => f 0) hh
      simp at this
      omega
    simp only [n1, n2, n3, if_false, if_true, zero_add] at h2
    have h3 := congrArg TrivSqZeroExt.snd h2
    simp at h3
