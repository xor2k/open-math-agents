import OMAStatements.S_mo_334778
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ
  dsimp only
  set A := OMA.S_mo_334778.phaseMatrix N M β θ
  set P := (X : Polynomial ℂ) ^ k %ₘ A.charpoly
  have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hdeg : A.charpoly.natDegree = N := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hP_coeff : ∀ j, N ≤ j → P.coeff j = 0 := by
    intro j hj
    apply Polynomial.coeff_eq_zero_of_degree_lt
    have hlt : P.degree < A.charpoly.degree := Polynomial.degree_modByMonic_lt _ hmonic
    have hdeg_eq : A.charpoly.degree = (N : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
    rw [hdeg_eq] at hlt
    exact lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr hj)
  have hP_eq : P = ∑ j ∈ Finset.range N, Polynomial.C (P.coeff j) * X ^ j := by
    ext j
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j < N
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · intro h
        exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero]
      · exact hP_coeff j (le_of_not_gt hj)
      · intro b hb
        have hbN : b < N := Finset.mem_range.mp hb
        have hne : j ≠ b := fun h => hj (h ▸ hbN)
        simp [hne]
  have hdiv : (X : Polynomial ℂ) ^ k = P + A.charpoly * ((X : Polynomial ℂ) ^ k /ₘ A.charpoly) :=
    (Polynomial.modByMonic_add_div ((X : Polynomial ℂ) ^ k) A.charpoly).symm
  have hAk : A ^ k = ∑ j ∈ Finset.range N, P.coeff j • A ^ j := by
    have h1 := congr_arg (Polynomial.aeval A) hdiv
    simp only [map_pow, Polynomial.aeval_X, map_add, map_mul, Matrix.aeval_self_charpoly,
      zero_mul, add_zero] at h1
    conv_lhs => rw [h1, hP_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
  rw [hAk, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul]
