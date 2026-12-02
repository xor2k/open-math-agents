import OMAStatements.S_mo_476699
import Mathlib

open Asymptotics Filter Finset

theorem OMA.solution : type_of% @OMA.S_mo_476699.main := by
  intro a ρ hρ hρ₁ h
  let p (n : ℕ) : ℝ := (n : ℝ) ^ ρ
  let q (n : ℕ) : ℝ := (n : ℝ) ^ (1 - ρ)
  let b (n : ℕ) : ℂ := if n = 0 then 0 else a n / (p n : ℂ)
  let B (n : ℕ) : ℂ := ∑ i ∈ range (n + 1), b i
  have hp (n : ℕ) : 0 ≤ p n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hq (n : ℕ) : 0 ≤ q n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp_mono : Monotone p :=
    fun m n hmn => Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) hρ.le
  have hq_mono : Monotone q :=
    fun m n hmn => Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) (by linarith)
  have hprod {n : ℕ} (hn : 1 ≤ n) : p n * q n = (n : ℝ) := by
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    change (n : ℝ) ^ ρ * (n : ℝ) ^ (1 - ρ) = (n : ℝ)
    rw [← Real.rpow_add hn', show ρ + (1 - ρ) = 1 by ring, Real.rpow_one]
  have hB (n : ℕ) : B n = ∑ i ∈ Icc 1 n, a i / (p i : ℂ) := by
    change (∑ i ∈ range (n + 1), b i) = _
    rw [← Nat.Ico_zero_eq_range,
      ← sum_Ico_consecutive b (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le n)),
      Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc]
    have hb₀ : b 0 = 0 := by simp [b]
    rw [Nat.Ico_zero_eq_range, sum_range_one, hb₀, zero_add]
    refine sum_congr rfl fun i hi => ?_
    change (if i = 0 then 0 else a i / (p i : ℂ)) = _
    apply if_neg
    have := (mem_Icc.mp hi).1
    omega
  have hb (i : ℕ) (hi : 1 ≤ i) : p i • b i = a i := by
    have hi' : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    change p i • (if i = 0 then 0 else a i / (p i : ℂ)) = _
    rw [if_neg (by omega), Complex.real_smul, mul_comm, div_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hi' ρ).ne'

  refine isLittleO_iff.mpr fun ε hε => ?_
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (h.bound hε₃)
  let K := max 1 K₀
  have hK : 1 ≤ K := le_max_left _ _
  have htail (n : ℕ) (hn : K ≤ n) : ‖B n‖ ≤ (ε / 3) * q n := by
    have hn₀ : K₀ ≤ n := (le_max_right 1 K₀).trans hn
    have hn' := hK₀ n hn₀
    change ‖∑ i ∈ Icc 1 n, a i / (p i : ℂ)‖ ≤ (ε / 3) * ‖q n‖ at hn'
    rwa [Real.norm_of_nonneg (hq n), ← hB n] at hn'

  -- Abel summation on the tail leaves a fixed initial contribution.
  let C : ℂ := (∑ i ∈ Ico 1 K, a i) - p K • (∑ i ∈ range K, b i)
  have hC : (fun _ : ℕ => C) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
    (isLittleO_const_id_atTop C).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [hC.bound hε₃, eventually_ge_atTop K] with N hCN hKN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg N)] at hCN ⊢
  have hparts : (∑ i ∈ Icc 1 N, a i) =
      C + p N • B N - ∑ i ∈ Ico K N, (p (i + 1) - p i) • B i := by
    have hsum : (∑ i ∈ Ico K (N + 1), a i) = ∑ i ∈ Ico K (N + 1), p i • b i := by
      exact sum_congr rfl fun i hi => (hb i (hK.trans (mem_Ico.mp hi).1)).symm
    rw [← Ico_add_one_right_eq_Icc, ← sum_Ico_consecutive a hK (by omega), hsum,
      sum_Ico_by_parts p b (show K < N + 1 by omega), Nat.add_sub_cancel]
    change _ = (∑ i ∈ Ico 1 K, a i) - p K • (∑ i ∈ range K, b i) + p N • B N - _
    abel
  have hendpoint : ‖p N • B N‖ ≤ (ε / 3) * (N : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (hp N), ← hprod (hK.trans hKN), ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (htail N hKN) (hp N)
  have hsum : ‖∑ i ∈ Ico K N, (p (i + 1) - p i) • B i‖ ≤ (ε / 3) * (N : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Ico K N, ‖(p (i + 1) - p i) • B i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Ico K N, (p (i + 1) - p i) * ((ε / 3) * q N) := by
        refine sum_le_sum fun i hi => ?_
        have hdi : 0 ≤ p (i + 1) - p i := sub_nonneg.mpr (hp_mono (Nat.le_succ i))
        have hi' := mem_Ico.mp hi
        rw [norm_smul, Real.norm_of_nonneg hdi]
        exact mul_le_mul_of_nonneg_left ((htail i hi'.1).trans
          (mul_le_mul_of_nonneg_left (hq_mono hi'.2.le) hε₃.le)) hdi
      _ = (p N - p K) * ((ε / 3) * q N) := by
        rw [← sum_mul, sum_Ico_sub p hKN]
      _ ≤ p N * ((ε / 3) * q N) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (hp K)) (mul_nonneg hε₃.le (hq N))
      _ = (ε / 3) * (N : ℝ) := by rw [mul_left_comm, hprod (hK.trans hKN)]
  rw [hparts]
  calc
    _ ≤ ‖C + p N • B N‖ + ‖∑ i ∈ Ico K N, (p (i + 1) - p i) • B i‖ := norm_sub_le _ _
    _ ≤ (‖C‖ + ‖p N • B N‖) + ‖∑ i ∈ Ico K N, (p (i + 1) - p i) • B i‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ ε * (N : ℝ) := by linarith
