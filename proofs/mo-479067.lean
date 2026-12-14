import OMAStatements.S_mo_479067
import Mathlib

open Finset Real

namespace LevelBounds

lemma rearrange (N : ℕ) (hN : 1 ≤ N) :
    (∏ k ∈ range N.primeFactors.card, Nat.nth Nat.Prime k) ≤ N ∧
    ∑ p ∈ N.primeFactors, (1 : ℝ) / p ≤
      ∑ k ∈ range N.primeFactors.card, (1 : ℝ) / Nat.nth Nat.Prime k := by
  let e := N.primeFactors.orderIsoOfFin rfl
  have hp (i : Fin N.primeFactors.card) : Nat.Prime (e i).val :=
    Nat.prime_of_mem_primeFactors (e i).property
  have hc (k : ℕ) (hk : k < N.primeFactors.card) :
      k ≤ Nat.count Nat.Prime (e ⟨k, hk⟩).val := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < N.primeFactors.card := by omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk')
        (Nat.count_strict_mono (hp ⟨k, hk'⟩)
          (show e ⟨k, hk'⟩ < e ⟨k+1, hk⟩ from e.strictMono (Fin.mk_lt_mk.mpr (by omega)))))
  have he (i : Fin N.primeFactors.card) : Nat.nth Nat.Prime i.val ≤ (e i).val :=
    (Nat.nth_monotone Nat.infinite_setOfPred_prime (hc i.val i.isLt)).trans_eq
      (Nat.nth_count (hp i))
  constructor
  · apply le_trans _ (Nat.le_of_dvd hN N.prod_primeFactors_dvd)
    erw [← Fin.prod_univ_eq_prod_range, ← prod_finset_coe (fun p : ℕ => p) N.primeFactors,
      ← Equiv.prod_comp e.toEquiv (fun p => p.val)]
    exact prod_le_prod' fun i _ => he i
  · erw [← Fin.sum_univ_eq_sum_range, ← sum_finset_coe, ← Equiv.sum_comp e.toEquiv (fun p => (1 : ℝ) / p.val)]
    apply sum_le_sum
    intro i _
    exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.prime_nth_prime i.val).pos)
      (by exact_mod_cast he i)

lemma harmonic (m : ℕ) :
    ∑ k ∈ range m, (1 : ℝ) / Nat.nth Nat.Prime k ≤ log (m + 1 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h : (m : ℝ) + 2 ≤ Nat.nth Nat.Prime m := by
      exact_mod_cast Nat.add_two_le_nth_prime m
    apply (add_le_add ih (one_div_le_one_div_of_le (by positivity) h)).trans
    have hl := log_le_sub_one_of_pos
      (show 0 < ((m : ℝ) + 1) / (m + 2) by positivity)
    rw [log_div (by positivity) (by positivity)] at hl
    have eq : ((m : ℝ) + 1) / (m + 2) + 1 / (m + 2) = 1 := by
      rw [← add_div, show (m : ℝ) + 1 + 1 = m + 2 by ring, div_self (by positivity)]
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
    linarith

lemma growth (m : ℕ) (hm : 5 ≤ m) :
    (m : ℝ) + 1 ≤ log (∏ k ∈ range m, ((k : ℝ) + 2)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h := log_le_log (by positivity : (0 : ℝ) < 2 ^ 9)
      (show (2 : ℝ) ^ 9 ≤ ∏ k ∈ range 5, ((k : ℝ) + 2) by
        norm_num [prod_range_succ])
    rw [log_pow] at h
    norm_num at h ⊢
    linarith [log_two_gt_d9]
  | succ m hm ih =>
    have h := log_le_log (by positivity : (0 : ℝ) < 2 ^ 2)
      (show (2 : ℝ) ^ 2 ≤ (m : ℝ) + 2 by exact_mod_cast (show 2^2 ≤ m + 2 by omega))
    rw [log_pow] at h
    rw [prod_range_succ, log_mul (by positivity) (by positivity), Nat.cast_succ]
    norm_num at h
    linarith [log_two_gt_d9]

end LevelBounds

open LevelBounds

theorem OMA.solution : type_of% @OMA.S_mo_479067.main := by
  refine ⟨?_, rearrange, ?_⟩
  · intro N f g h
    have hs (p : ℕ) (hp : p ∈ N.primeFactors) : f p ^ 2 ≤ 4 := by
      nlinarith [sq_abs (f p), (h p hp).1, abs_nonneg (f p)]
    constructor
    · rw [mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro p hp
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p), ← mul_div_assoc, mul_one]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (sq_nonneg (f p))]
      linarith [(h p hp).2, hs p hp]
    · rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (hs p hp) (Nat.cast_nonneg p)
  · intro N hN
    have hlog : 0 < log (log (N : ℝ)) := by
      apply log_pos
      have h := log_le_log (by positivity : (0 : ℝ) < 2 ^ 3)
        (show (2 : ℝ) ^ 3 ≤ N by norm_num; exact hN)
      rw [log_pow] at h
      norm_num at h
      linarith [log_two_gt_d9]
    by_cases hm : 5 ≤ N.primeFactors.card
    · obtain ⟨hp, hs⟩ := rearrange N (by omega)
      have hb : (∏ k ∈ range N.primeFactors.card, ((k : ℝ) + 2)) ≤ N := by
        have hprod : (∏ k ∈ range N.primeFactors.card, (k + 2)) ≤ N :=
          le_trans (prod_le_prod' fun k _ => Nat.add_two_le_nth_prime k) hp
        exact_mod_cast hprod
      have hg := (growth _ hm).trans (log_le_log (by positivity) hb)
      exact (hs.trans ((LevelBounds.harmonic _).trans (log_le_log (by positivity) hg))).trans
        (le_add_of_nonneg_right (by positivity))
    · calc
        _ ≤ ∑ _p ∈ N.primeFactors, (1 : ℝ) / 2 := by
          apply sum_le_sum
          intro p hp
          exact one_div_le_one_div_of_le (by norm_num)
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ 2 := by
          rw [sum_const, nsmul_eq_mul]
          have hc : (N.primeFactors.card : ℝ) ≤ 4 := by
            exact_mod_cast (show N.primeFactors.card ≤ 4 by omega)
          linarith
        _ ≤ _ := by
          rw [← sub_le_iff_le_add', le_div_iff₀ hlog]
          nlinarith [sq_nonneg (log (log (N : ℝ)) - 1)]
