import OMAStatements.S_arxiv_2604_15189
import Mathlib

namespace OMA.S_arxiv_2604_15189.Aux
open OMA.S_arxiv_2604_15189

lemma supp_card {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) :
    Q.support.card ≤ (Q.totalDegree + 1) ^ n := by
  have : Q.support.card ≤ (Fintype.piFinset (fun _ : Fin n => Finset.range (Q.totalDegree + 1))).card := by
    apply Finset.card_le_card_of_injOn (fun m i => m i)
    · intro m hm
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      intro i
      have h1 := MvPolynomial.le_totalDegree hm
      have h2 : m i ≤ m.sum (fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · intro a _ b _ h
      ext i
      exact congrFun h i
  simpa using this

lemma normsq_le {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) (τ : ℝ)
    (h : ∀ m ∈ Q.support, |((Q.coeff m : ℤ) : ℝ)| ≤ Real.exp τ) :
    projectiveNormSq Q ≤ Q.support.card * Real.exp (2 * τ) := by
  unfold projectiveNormSq
  calc _ ≤ ∑ m ∈ Q.support, Real.exp (2 * τ) := by
        apply Finset.sum_le_sum
        intro m hm
        have hmult : (1:ℝ) ≤ (Nat.multinomial Finset.univ
          (Fin.cons (Q.totalDegree - m.sum (fun _ k => k)) (fun i => m i) : Fin (n+1) → ℕ) : ℝ) := by
          exact_mod_cast Nat.multinomial_pos _ _
        have h1 : ((Q.coeff m : ℤ) : ℝ) ^ 2 ≤ Real.exp (2 * τ) := by
          have := h m hm
          have h0 := abs_nonneg ((Q.coeff m : ℤ) : ℝ)
          rw [← sq_abs, two_mul, Real.exp_add]
          rw [pow_two]
          exact mul_le_mul this this h0 (Real.exp_pos _).le
        calc _ ≤ ((Q.coeff m : ℤ) : ℝ) ^ 2 := div_le_self (sq_nonneg _) hmult
          _ ≤ _ := h1
    _ = _ := by simp

end OMA.S_arxiv_2604_15189.Aux

open OMA.S_arxiv_2604_15189 OMA.S_arxiv_2604_15189.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15189.main := by
  intro n Q δ τ _ hδ hτ hd hc
  have hlogδ : 0 ≤ Real.log δ := Real.log_nonneg (by linarith)
  have hS0 : 0 ≤ projectiveNormSq Q := by
    unfold projectiveNormSq
    apply Finset.sum_nonneg
    intro m _
    positivity
  have hbound : projectiveNormSq Q ≤ Real.exp (2 * τ) * δ ^ (2 * n) := by
    refine (normsq_le Q τ hc).trans ?_
    have hc1 : (Q.support.card : ℝ) ≤ ((Q.totalDegree : ℝ) + 1) ^ n := by
      exact_mod_cast supp_card Q
    have hc2 : ((Q.totalDegree : ℝ) + 1) ^ n ≤ (δ ^ 2) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    rw [← pow_mul] at hc2
    have := mul_le_mul_of_nonneg_right (hc1.trans hc2) (Real.exp_pos (2 * τ)).le
    linarith
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
    positivity
  · rw [Real.log_sqrt hS0]
    have := Real.log_le_log hpos hbound
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at this
    push_cast at this
    linarith
