import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1
open MvPolynomial
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1.H2 := by
  classical
  intro s c hc
  let exponent (j : Fin s × Fin s) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := Ne.symm h01
  have exponent_zero (j : Fin s × Fin s) : exponent j 0 = j.1.val := by
    simp only [exponent, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, add_zero]
  have exponent_one (j : Fin s × Fin s) : exponent j 1 = j.2.val := by
    simp only [exponent, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h10, zero_add]
  have exponent_injective : Function.Injective exponent := by
    intro j k h
    apply Prod.ext
    · apply Fin.ext
      simpa only [exponent_zero] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    · apply Fin.ext
      simpa only [exponent_one] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
  let F : MvPolynomial (Fin 2) ℝ :=
    ∑ j : Fin s × Fin s, monomial (exponent j) (c j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hF
    apply hc
    funext j
    have hcoeff : coeff (exponent j) F = c j := by
      dsimp only [F]
      rw [coeff_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [coeff_monomial, if_pos rfl]
      · intro k _ hk
        have hne : exponent k ≠ exponent j := fun h => hk (exponent_injective h)
        rw [coeff_monomial, if_neg hne]
    rw [hF, coeff_zero] at hcoeff
    exact hcoeff.symm
  · dsimp only [F]
    apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_monomial_le (exponent j) (c j)).trans ?_
    rw [Finsupp.sum_fintype (exponent j) (fun _ : Fin 2 => (id : ℕ → ℕ))
      (fun _ => rfl), Fin.sum_univ_two]
    change exponent j 0 + exponent j 1 ≤ 2 * s
    rw [exponent_zero, exponent_one]
    have hfirst := j.1.isLt
    have hsecond := j.2.isLt
    omega
  · intro x
    dsimp only [F]
    rw [eval_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [eval_monomial,
      Finsupp.prod_fintype (exponent j) (fun i n => x i ^ n) (fun i => pow_zero (x i)),
      Fin.prod_univ_two, exponent_zero, exponent_one]
