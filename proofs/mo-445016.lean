import OMAStatements.S_mo_445016

open Finset MvPolynomial
open scoped BigOperators

namespace OMA.S_mo_445016

private theorem euler_sum {ι : Type*} (i : Fin 5) (s : Finset ι) (f : ι → R) :
    euler i (∑ j ∈ s, f j) = ∑ j ∈ s, euler i (f j) := by
  simp only [euler, map_sum, mul_sum]

private theorem euler_sq_mul (i j k : Fin 5) :
    euler i (X j ^ 2 * X k ^ 2) =
      (if j = i then 2 * X i ^ 2 * X k ^ 2 else 0) +
      (if k = i then 2 * X i ^ 2 * X j ^ 2 else 0) := by
  have he : euler i (X j ^ 2 * X k ^ 2) =
      (Finsupp.single j 2 + Finsupp.single k 2 : Fin 5 →₀ ℕ) i • (X j ^ 2 * X k ^ 2) := by
    simp only [euler, X_pow_eq_monomial, monomial_mul, mul_one, X_mul_pderiv_monomial]
  rw [he, Finsupp.add_apply, add_nsmul, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk] <;> ring

private theorem euler_sq_sum (i : Fin 5) :
    euler i m22 =
      2 * X i ^ 2 * (∑ k ∈ univ.filter (fun k : Fin 5 => k ≠ i), X k ^ 2) := by
  simp only [m22, euler_sum, euler_sq_mul, sum_add_distrib]
  have hfirst (j : Fin 5) :
      (∑ k ∈ univ.filter (fun k => j < k), if j = i then 2 * X i ^ 2 * X k ^ 2 else 0 : R) =
        if j = i then ∑ k ∈ univ.filter (fun k => i < k), 2 * X i ^ 2 * X k ^ 2 else 0 := by
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  simp only [hfirst, sum_ite_eq', mem_univ, if_true, mem_filter, true_and, mul_sum]
  simp_rw [sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, h.ne, not_lt_of_gt h]
  · simp
  · simp [h, h.ne', not_lt_of_gt h]

private noncomputable def otherSquares (i j : Fin 5) : R :=
  ∑ k ∈ univ.filter (fun k : Fin 5 => k ≠ i ∧ k ≠ j), X k ^ 2

private theorem sum_otherSquares_add (i j : Fin 5) (h : j ≠ i) :
    (∑ k ∈ univ.filter (fun k : Fin 5 => k ≠ i), X k ^ 2 : R) =
      otherSquares i j + X j ^ 2 := by
  have hj : j ∈ univ.filter (fun k : Fin 5 => k ≠ i) := by simp [h]
  rw [← sum_erase_add _ _ hj]
  congr 1
  unfold otherSquares
  apply sum_congr _ (fun _ _ => rfl)
  ext k
  simp [and_comm]

/-- The term containing both squared variables cancels in the Euler difference. -/
private theorem euler_difference (i j : Fin 5) (h : i < j) :
    euler i m22 - euler j m22 =
      2 * (X i ^ 2 - X j ^ 2) * otherSquares i j := by
  have hsym : otherSquares j i = otherSquares i j := by simp [otherSquares, and_comm]
  rw [euler_sq_sum, euler_sq_sum, sum_otherSquares_add i j h.ne', sum_otherSquares_add j i h.ne, hsym]
  ring

private theorem pair_division (i j : Fin 5) (h : i < j) :
    algebraMap R K ((X i + X j) * (euler i m22 - euler j m22)) /
        algebraMap R K (X i - X j) =
      algebraMap R K (2 * ((X i + X j) ^ 2 * otherSquares i j)) := by
  have hn : algebraMap R K (X i - X j) ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective R K).ne (sub_ne_zero.mpr (X_injective.ne h.ne))
  apply (div_eq_iff hn).2
  rw [← map_mul, euler_difference i j h]
  congr 1
  ring

private theorem coeff_euler (i : Fin 5) (p : R) (d : Fin 5 →₀ ℕ) :
    (euler i p).coeff d = p.coeff d * (d i : ℚ) := by
  classical
  rw [euler, coeff_X_mul']
  by_cases h : i ∈ d.support
  · rw [if_pos h, coeff_pderiv, Finsupp.sub_add_single_one_cancel
      (Finsupp.mem_support_iff.mp h)]
    have hi : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    simp [Nat.cast_sub hi]
  · have hi : d i = 0 := Finsupp.notMem_support_iff.mp h
    simp [h, hi]

private theorem coeff_sq_mul (i k : Fin 5) :
    (X i ^ 2 * X k ^ 2 : R).coeff exponent211 = 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, coeff_monomial, if_neg]
  intro he
  have hp := congrArg (fun d : Fin 5 →₀ ℕ => d 1) he
  simp only [exponent211, Finsupp.add_apply, Finsupp.single_apply] at hp
  split_ifs at hp <;> omega

private theorem coeff_m22 : m22.coeff exponent211 = 0 := by
  simp [m22, coeff_sum, coeff_sq_mul]

private theorem coeff_mixed (i j k : Fin 5) (h : i < j) :
    (X i * X j * X k ^ 2 : R).coeff exponent211 =
      if i = 1 ∧ j = 2 ∧ k = 0 then 1 else 0 := by
  rw [X_pow_eq_monomial, X, X, monomial_mul, monomial_mul, mul_one, mul_one, coeff_monomial]
  have he : (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 2 = exponent211) ↔
      i = 1 ∧ j = 2 ∧ k = 0 := by
    rw [Finsupp.ext_iff]
    simp only [exponent211, Finsupp.add_apply, Finsupp.single_apply]
    revert i j k
    decide
  simp only [he]

private theorem coeff_interaction :
    (∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
      (X i + X j) ^ 2 * otherSquares i j : R).coeff exponent211 = 2 := by
  have hexpand (i j k : Fin 5) :
      ((X i + X j) ^ 2 * X k ^ 2 : R) =
        X i ^ 2 * X k ^ 2 + X j ^ 2 * X k ^ 2 + C 2 * (X i * X j * X k ^ 2) := by
    rw [map_ofNat C 2]
    ring
  simp only [otherSquares, mul_sum, hexpand, coeff_sum, coeff_add, coeff_C_mul,
    coeff_sq_mul, zero_add]
  -- Only the pair (1, 2) with squared variable 0 contributes.
  rw [sum_eq_single (1 : Fin 5)]
  · rw [sum_eq_single (2 : Fin 5)]
    · rw [sum_eq_single (0 : Fin 5)]
      · rw [coeff_mixed 1 2 0 (by decide), if_pos ⟨rfl, rfl, rfl⟩, mul_one]
      · intro k _ h
        rw [coeff_mixed 1 2 k (by decide), if_neg (fun hk => h hk.2.2), mul_zero]
      · simp
    · intro j hj h
      apply sum_eq_zero
      intro k _
      rw [coeff_mixed 1 j k (mem_filter.mp hj).2, if_neg (fun hjk => h hjk.2.1), mul_zero]
    · simp [Fin.lt_def]
  · intro i _ h
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro k _
    rw [coeff_mixed i j k (mem_filter.mp hj).2, if_neg (fun hijk => h hijk.1), mul_zero]
  · simp

end OMA.S_mo_445016

open OMA.S_mo_445016

theorem OMA.solution : type_of% @OMA.S_mo_445016.main := by
  intro α
  let diag : R := C (α / 2) * ∑ i, euler i (euler i m22)
  let interaction : R := ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
    (X i + X j) ^ 2 * otherSquares i j
  refine ⟨diag + interaction, ?_, ?_⟩
  · have hs :
        (∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
          algebraMap R K ((X i + X j) * (euler i m22 - euler j m22)) /
            algebraMap R K (X i - X j)) =
          algebraMap R K (2 * interaction) := by
      simp only [interaction, mul_sum, map_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j hj
      exact pair_division i j (mem_filter.mp hj).2
    rw [hamiltonian, hs, map_add, ← map_mul]
    have hc : (C (1 / 2 : ℚ) : R) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    rw [← mul_assoc, hc, one_mul]
  · rw [coeff_add, show interaction.coeff exponent211 = 2 from coeff_interaction]
    simp [diag, coeff_C_mul, coeff_sum, coeff_euler, coeff_m22]
