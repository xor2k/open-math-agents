import OMAStatements.S_arxiv_1812_05203
import Mathlib

namespace OMA_H_S

lemma rec_unit {n : ℕ} (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) (K : ℕ) :
    ∃ k, K ≤ k ∧ ∀ i, ‖u i ^ k - 1‖ < 1/2 := by
  let v : ℕ → (Fin n → ℂ) := fun k i => u i ^ k
  have hb : ∀ k, v k ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    intro k
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp [v, hu i]
  obtain ⟨a, _, φ, hφ, ht⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hb
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq (1/2) (by norm_num)
  have h1 : (N + φ N + K) ≤ φ (N + φ N + K) := hφ.id_le _
  refine ⟨φ (N + φ N + K) - φ N, by omega, fun i => ?_⟩
  have h2 := hN (N + φ N + K) (by omega) N le_rfl
  have h3 := (dist_le_pi_dist (v (φ (N + φ N + K))) (v (φ N)) i).trans_lt h2
  rw [dist_eq_norm] at h3
  have e : u i ^ φ (N + φ N + K) - u i ^ φ N = u i ^ φ N * (u i ^ (φ (N + φ N + K) - φ N) - 1) := by
    rw [mul_sub, mul_one, ← pow_add]
    congr 2
    omega
  simp only [v] at h3
  rw [e, norm_mul, norm_pow, hu i, one_pow, one_mul] at h3
  exact h3

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_05203.main := by
  intro n α hprod
  unfold OMA.S_arxiv_1812_05203.IsTempered OMA.S_arxiv_1812_05203.HasSubexponentialPowerSums
    OMA.S_arxiv_1812_05203.powerSum
  have hne : ∀ i, 0 < ‖α i‖ := by
    intro i
    refine lt_of_le_of_ne (norm_nonneg _) (fun h => ?_)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h.symm] at hprod
    exact zero_ne_one hprod
  have key : (∀ i, ‖α i‖ ≤ 1) → ∀ i, ‖α i‖ = 1 := by
    intro h i
    refine le_antisymm (h i) ?_
    rw [← hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => h j))
  refine ⟨⟨?_, ?_⟩, ⟨fun h i => (h i).le, key⟩⟩
  · intro h R hR
    refine ⟨n, fun k => ?_⟩
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_pow, h, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hR.le)
  · intro h
    apply key
    by_contra hc
    push Not at hc
    obtain ⟨i0, hi0⟩ := hc
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖α i‖) ⟨i0, Finset.mem_univ _⟩
    set M := ‖α j‖ with hM
    have hM1 : 1 < M := lt_of_lt_of_le hi0 (hj i0 (Finset.mem_univ _))
    obtain ⟨R, hR1, hRM⟩ := exists_between hM1
    obtain ⟨C, hC⟩ := h R hR1
    have hR0 : 0 < R := by linarith
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2*C) ((one_lt_div hR0).2 hRM)
    let u : Fin n → ℂ := fun i => α i / (‖α i‖ : ℂ)
    have hu : ∀ i, ‖u i‖ = 1 := by
      intro i
      simp only [u, norm_div, Complex.norm_real, norm_norm]
      exact div_self (hne i).ne'
    obtain ⟨k, hk, hk'⟩ := OMA_H_S.rec_unit u hu K
    have hre : ∀ i, ‖α i‖^k * (1/2) ≤ (α i ^ k).re := by
      intro i
      have e : α i = (‖α i‖ : ℂ) * u i := by
        have : (‖α i‖ : ℂ) ≠ 0 := by exact_mod_cast (hne i).ne'
        simp only [u]; field_simp
      have h1 : 1/2 ≤ (u i ^ k).re := by
        have := (Complex.abs_re_le_norm (u i ^ k - 1)).trans (hk' i).le
        rw [Complex.sub_re, Complex.one_re, abs_le] at this
        linarith [this.1]
      have e2 : α i ^ k = ((‖α i‖^k : ℝ) : ℂ) * u i ^ k := by
        conv_lhs => rw [e]
        rw [mul_pow, Complex.ofReal_pow]
      rw [e2, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg _) _)
    have h1 : M^k * (1/2) ≤ (∑ i, α i ^ k).re := by
      rw [Complex.re_sum]
      refine (hre j).trans (Finset.single_le_sum (f := fun i => (α i ^ k).re) (fun i _ => ?_) (Finset.mem_univ j))
      exact le_trans (mul_nonneg (pow_nonneg (norm_nonneg _) _) (by norm_num)) (hre i)
    have h2 := h1.trans ((Complex.re_le_norm _).trans (hC k))
    have h3 : (M/R)^K ≤ (M/R)^k := pow_le_pow_right₀ ((one_lt_div hR0).2 hRM).le hk
    have h4 : (M/R)^k ≤ 2*C := by
      rw [div_pow, div_le_iff₀ (pow_pos hR0 _)]
      linarith
    linarith
