import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1.H2 := by
  classical
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1.H2
  intro D hD
  let L : ℝ := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let C : ℝ := 4 * D / L ^ 2
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, ?_⟩
  intro A hA
  let f : ℕ → ℝ := fun n => Real.log (n : ℝ) / n
  let P : ℕ → Finset ℕ := fun k => A ∩ Finset.Icc 1 (2 ^ k)
  let R : ℕ → ℝ := fun k => C / ((k + 1 : ℕ) : ℝ)
  have hpow (k : ℕ) : 0 < (2 : ℕ) ^ k := by positivity
  have hP (k : ℕ) : P k ⊆ P (k + 1) := by
    intro n hn
    change n ∈ A ∩ Finset.Icc 1 (2 ^ k) at hn
    change n ∈ A ∩ Finset.Icc 1 (2 ^ (k + 1))
    obtain ⟨ha, hi⟩ := Finset.mem_inter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    refine Finset.mem_inter.mpr ⟨ha, Finset.mem_Icc.mpr ⟨hlo, ?_⟩⟩
    rw [pow_succ]
    omega
  have hstep (k : ℕ) :
      (∑ n ∈ P (k + 1) \ P k, f n) ≤ R k - R (k + 1) := by
    let u : ℝ := (2 : ℝ) ^ k
    let t : ℝ := ((k + 1 : ℕ) : ℝ)
    have hu : 0 < u := by
      dsimp only [u]
      positivity
    have ht : 1 ≤ t := by
      change (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
      exact_mod_cast (show 1 ≤ k + 1 by omega)
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have ht1 : 0 < t + 1 := add_pos ht0 zero_lt_one
    have htL : 0 < t * L := mul_pos ht0 hL
    have hcast : ((↑((2 : ℕ) ^ k)) : ℝ) = u := by
      simp [u]
    have hcastNext : ((↑((2 : ℕ) ^ (k + 1))) : ℝ) = 2 * u := by
      calc
        _ = u * 2 := by
          rw [pow_succ, Nat.cast_mul, hcast] <;> norm_num
        _ = 2 * u := mul_comm _ _
    have hlog : Real.log ((↑((2 : ℕ) ^ (k + 1))) : ℝ) = t * L := by
      simp [Nat.cast_pow, Real.log_pow, t, L]
    have hpoint (n : ℕ) (hn : n ∈ P (k + 1) \ P k) :
        f n ≤ (t * L) / u := by
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hn
      change n ∈ A ∩ Finset.Icc 1 (2 ^ (k + 1)) at hmem
      change n ∉ A ∩ Finset.Icc 1 (2 ^ k) at hnot
      obtain ⟨ha, hi⟩ := Finset.mem_inter.mp hmem
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
      have hnlo : (2 : ℕ) ^ k ≤ n := by
        by_contra hnle
        exact hnot (Finset.mem_inter.mpr ⟨ha, Finset.mem_Icc.mpr ⟨hlo, by omega⟩⟩)
      have hnloReal : u ≤ (n : ℝ) := by
        rw [← hcast]
        exact_mod_cast hnlo
      have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le hu hnloReal
      have hnlog : Real.log (n : ℝ) ≤ t * L := by
        rw [← hlog]
        exact Real.log_le_log hnpos (by exact_mod_cast hhi)
      change Real.log (n : ℝ) / n ≤ (t * L) / u
      exact div_le_div₀ htL.le hnlog hu hnloReal
    have hprefixCard : ((P (k + 1)).card : ℝ) ≤ D * (2 * u) / (t * L) ^ 3 := by
      apply (le_div_iff₀ (pow_pos htL 3)).2
      have h := hA ((2 : ℕ) ^ (k + 1)) (hpow (k + 1))
      rw [hlog, hcastNext] at h
      exact h
    have hcard : ((P (k + 1) \ P k).card : ℝ) ≤ ((P (k + 1)).card : ℝ) := by
      exact_mod_cast
        (Finset.card_le_card (Finset.sdiff_subset : P (k + 1) \ P k ⊆ P (k + 1)))
    have hbound : (∑ n ∈ P (k + 1) \ P k, f n) ≤ C / (2 * t ^ 2) := by
      calc
        _ ≤ ∑ _n ∈ P (k + 1) \ P k, (t * L) / u := Finset.sum_le_sum hpoint
        _ = ((P (k + 1) \ P k).card : ℝ) * ((t * L) / u) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D * (2 * u) / (t * L) ^ 3) * ((t * L) / u) :=
          mul_le_mul_of_nonneg_right (hcard.trans hprefixCard) (div_nonneg htL.le hu.le)
        _ = C / (2 * t ^ 2) := by
          dsimp only [C]
          field_simp [hu.ne', ht0.ne', hL.ne', htL.ne'] <;> ring
    have hdenom : t * (t + 1) ≤ 2 * t ^ 2 := by
      nlinarith only [mul_nonneg ht0.le (sub_nonneg.mpr ht)]
    calc
      _ ≤ C / (2 * t ^ 2) := hbound
      _ ≤ C / (t * (t + 1)) :=
        div_le_div_of_nonneg_left hC.le (mul_pos ht0 ht1) hdenom
      _ = R k - R (k + 1) := by
        have hnext : ((k + 1 + 1 : ℕ) : ℝ) = t + 1 := by
          simp only [t, Nat.cast_add, Nat.cast_one]
        change C / (t * (t + 1)) = C / t - C / ((k + 1 + 1 : ℕ) : ℝ)
        rw [hnext]
        field_simp [ht0.ne', ht1.ne'] <;> ring
  have hsum (k : ℕ) : (∑ n ∈ P k, f n) ≤ C - R k := by
    induction k with
    | zero =>
        have hz : (∑ n ∈ P 0, f n) = 0 := by
          apply Finset.sum_eq_zero
          intro n hn
          change n ∈ A ∩ Finset.Icc 1 (2 ^ 0) at hn
          obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hn).2
          rw [pow_zero] at hhi
          have he : n = 1 := le_antisymm hhi hlo
          simp [he, f]
        simp [hz, R]
    | succ k ih =>
        rw [← Finset.sum_sdiff (f := f) (hP k)]
        calc
          _ ≤ (R k - R (k + 1)) + (C - R k) := add_le_add (hstep k) ih
          _ = C - R (k + 1) := by ring
  have hpowBound (k : ℕ) : k ≤ (2 : ℕ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hk := hpow k
        rw [pow_succ]
        omega
  let K : ℕ := ∑ n ∈ A, n
  have hnK (n : ℕ) (hn : n ∈ A) : n ≤ (2 : ℕ) ^ K := by
    have hn' : n ≤ K :=
      Finset.single_le_sum (f := fun m : ℕ => m) (fun m _ => Nat.zero_le m) hn
    exact hn'.trans (hpowBound K)
  have hEq : (∑ n ∈ P K, f n) = ∑ n ∈ A, f n := by
    apply Finset.sum_subset
    · intro n hn
      change n ∈ A ∩ Finset.Icc 1 (2 ^ K) at hn
      exact (Finset.mem_inter.mp hn).1
    · intro n ha hn
      change n ∉ A ∩ Finset.Icc 1 (2 ^ K) at hn
      have hz : n = 0 := by
        by_contra hne
        exact hn (Finset.mem_inter.mpr ⟨ha, Finset.mem_Icc.mpr ⟨by omega, hnK n ha⟩⟩)
      simp [f, hz]
  have hR : 0 ≤ R K := by
    dsimp only [R]
    positivity
  change (∑ n ∈ A, f n) ≤ C
  rw [← hEq]
  exact (hsum K).trans (sub_le_self C hR)
