import OMAStatements.S_mo_355091
import Mathlib.RingTheory.Ideal.Int
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

open scoped Classical
open NumberField Ideal Finset Real

namespace PrimeBounds

variable (K : Type) [Field K] [NumberField K]

noncomputable def primes (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset.filter
    (fun P => P.IsPrime ∧ P ≠ ⊥)

lemma mem {n : ℕ} {P : Ideal (𝓞 K)} :
    P ∈ primes K n ↔ P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P ≤ n := by
  simp [primes, and_assoc, and_left_comm, and_comm]

lemma bound (n : ℕ) :
    ∑ P ∈ primes K n, log (absNorm P : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * log 4 * n := by
  have hd : (∏ P ∈ primes K n, P) ∣ span {(primorial n : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro P hP Q hQ h
      obtain ⟨hp, hp', _⟩ := (mem K).mp hP
      obtain ⟨hq, hq', _⟩ := (mem K).mp hQ
      have := hp.isMaximal_of_ne_bot hp'
      have := hq.isMaximal_of_ne_bot hq'
      exact Ideal.isCoprime_of_isMaximal h
    · intro P hP
      obtain ⟨hp, hp', hn⟩ := (mem K).mp hP
      have : NeZero P := ⟨hp'⟩
      have h := Nat.absNorm_under_prime P
      have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hp'))
        (Int.absNorm_under_dvd_absNorm P)
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      obtain ⟨k, hk⟩ := h.dvd_primorial_iff.mpr (hl.trans hn)
      rw [hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Int.absNorm_under_mem P)
  have he := absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
  rw [map_prod, absNorm_span_natCast, RingOfIntegers.rank] at he
  have hb := (Nat.le_of_dvd (pow_pos (primorial_pos n) _) he).trans
    (Nat.pow_le_pow_left (primorial_le_four_pow n) _)
  have hr : (∏ P ∈ primes K n, (absNorm P : ℝ)) ≤
      ((4 : ℝ) ^ n) ^ Module.finrank ℚ K := by exact_mod_cast hb
  have pos : ∀ P ∈ primes K n, 0 < (absNorm P : ℝ) := fun P hP =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr ((mem K).mp hP).2.1))
  have hl := Real.log_le_log (Finset.prod_pos pos) hr
  rw [Real.log_prod (fun P hP => (pos P hP).ne'), Real.log_pow, Real.log_pow] at hl
  exact hl.trans_eq (by ring)

lemma convertSum (n : ℕ) (f : Ideal (𝓞 K) → ℝ) :
    (∑ᶠ P, if P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P ≤ n then f P else 0) =
      ∑ P ∈ primes K n, f P := by
  rw [finsum_eq_sum_of_support_subset _ (s := primes K n)]
  · exact sum_congr rfl fun P hP => if_pos ((mem K).mp hP)
  · intro P hP
    rw [SetLike.mem_coe]
    exact (mem K).mpr (by
      by_contra h
      exact hP (if_neg h))

lemma weighted (n : ℕ) (hn : 1 ≤ n) :
    (∑ P ∈ primes K n, log (absNorm P : ℝ) / (absNorm P : ℝ)) -
      (∑ P ∈ primes K n, log (absNorm P : ℝ)) / n ≤
      (Module.finrank ℚ K : ℝ) * log 4 * log n := by
  let C := (Module.finrank ℚ K : ℝ) * log 4
  have hc : 0 ≤ C := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sum_div, ← sum_sub_distrib]
    simp only [Nat.cast_one, log_one, mul_zero]
    apply sum_nonpos
    intro P hP
    obtain ⟨_, hp, hl⟩ := (mem K).mp hP
    have h := absNorm_eq_zero_iff.not.mpr hp
    simp [show absNorm P = 1 by omega]
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by positivity
    have hs : primes K n ⊆ primes K (n+1) := by
      intro P hP
      obtain ⟨hp, h, hl⟩ := (mem K).mp hP
      exact (mem K).mpr ⟨hp, h, Nat.le_succ_of_le hl⟩
    rw [sum_div, ← sum_sub_distrib, ← sum_subset hs]
    · rw [sum_sub_distrib, ← sum_div, Nat.cast_succ]
      have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < ((n : ℝ)+1) / n by positivity)
      rw [Real.log_div (by positivity) hn'.ne', inv_div] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hc
      have hx := mul_le_mul_of_nonneg_right (bound K n)
        (show 0 ≤ 1 / (n : ℝ) - 1 / (n + 1 : ℝ) from
          sub_nonneg.mpr (one_div_le_one_div_of_le hn' (by linarith)))
      change _ ≤ C * (n : ℝ) * (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) at hx
      rw [show C * (n : ℝ) * (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) =
        C * (1 - (n : ℝ) / (n + 1 : ℝ)) by field_simp] at hx
      dsimp [C] at hmul hx
      simp only [div_eq_mul_inv] at ih hx hmul ⊢
      linarith
    · intro P hP h
      obtain ⟨hp, hne, hl⟩ := (mem K).mp hP
      have ht : ¬ absNorm P ≤ n := fun he => h ((mem K).mpr ⟨hp, hne, he⟩)
      simp [show absNorm P = n + 1 by omega]

end PrimeBounds

open PrimeBounds

theorem OMA.solution : type_of% @OMA.S_mo_355091.main := by
  intro K _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (primes K n).finite_toSet.subset fun P h => (mem K).mpr h
  · intro n
    rw [convertSum K]
    exact (bound K n).trans_eq (by ring)
  · intro n hn
    rw [convertSum K]
    have h := (div_le_iff₀ (show 0 < (n : ℝ) by positivity)).mpr (bound K n)
    linarith [weighted K n hn]
