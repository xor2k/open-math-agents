import OMAStatements.S_mo_140095
import Mathlib

namespace OMA.P_mo_140095

open scoped BigOperators
open OMA.S_mo_140095

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

lemma phase_nat_mul (r : ℕ) (x : ℝ) : phase ((r : ℝ) * x) = phase x ^ r := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Jordan type bound: the chord is at least four times the distance to the integers -/
lemma four_nearInt_le (x : ℝ) : 4 * nearInt x ≤ ‖phase x - 1‖ := by
  have h1 : phase x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold phase
    rw [mul_comm]
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h2 : 2 * Real.pi * x / 2 = Real.pi * (x - (round x : ℤ)) + (round x : ℤ) * Real.pi := by
    ring
  rw [h2, Real.sin_add_int_mul_pi, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hd : |x - (round x : ℤ)| ≤ 1 / 2 := abs_sub_round x
  have hpi := Real.pi_pos
  have h3 : |Real.pi * (x - (round x : ℤ))| = Real.pi * |x - (round x : ℤ)| := by
    rw [abs_mul, abs_of_pos hpi]
  have h4 : |Real.pi * (x - (round x : ℤ))| ≤ Real.pi := by
    rw [h3]
    nlinarith
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi h4, h3]
  have h5 := Real.mul_le_sin (x := Real.pi * |x - (round x : ℤ)|)
    (mul_nonneg hpi.le (abs_nonneg _)) (by nlinarith)
  have h6 : 2 / Real.pi * (Real.pi * |x - (round x : ℤ)|) = 2 * |x - (round x : ℤ)| := by
    field_simp
  rw [h6] at h5
  unfold nearInt
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

lemma geom (z : ℂ) (R : ℕ) : (∑ r ∈ Finset.Icc 1 R, z ^ r) * (z - 1) = z ^ (R + 1) - z := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

lemma avg_bound (R : ℕ) (hR : 0 < R) (x : ℝ) :
    (R : ℝ)⁻¹ * ‖∑ r ∈ Finset.Icc 1 R, phase ((r : ℝ) * x)‖
      ≤ 3 / 2 * (1 / ((R : ℝ) * nearInt x + 1)) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hy : 0 ≤ nearInt x := abs_nonneg _
  have e : ∑ r ∈ Finset.Icc 1 R, phase ((r : ℝ) * x) = ∑ r ∈ Finset.Icc 1 R, phase x ^ r :=
    Finset.sum_congr rfl fun r _ => phase_nat_mul r x
  rw [e]
  set a := ‖∑ r ∈ Finset.Icc 1 R, phase x ^ r‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have h1 : a ≤ R := by
    calc a ≤ ∑ r ∈ Finset.Icc 1 R, ‖phase x ^ r‖ := norm_sum_le _ _
      _ = ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) :=
        Finset.sum_congr rfl fun r _ => by rw [norm_pow, norm_phase, one_pow]
      _ = R := by simp
  have h2 : a * ‖phase x - 1‖ ≤ 2 := by
    rw [ha, ← norm_mul, geom]
    calc ‖phase x ^ (R + 1) - phase x‖ ≤ ‖phase x ^ (R + 1)‖ + ‖phase x‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_phase, one_pow]; norm_num
  have h3 : a * nearInt x ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (four_nearInt_le x) ha0
    linarith
  have hpos : 0 < (R : ℝ) * nearInt x + 1 := by positivity
  have h4 : a * ((R : ℝ) * nearInt x + 1) ≤ 3 / 2 * R := by
    have := mul_le_mul_of_nonneg_left h3 hRr.le
    nlinarith
  rw [inv_mul_eq_div, div_le_iff₀ hRr, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact h4

lemma split_modes (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : ⌊K⌋₊ ≤ N) :
    (modes N).filter (fun (j : ℤ) => ¬ K < |(j : ℝ)|) = modes ⌊K⌋₊ := by
  ext j
  have key : |(j : ℝ)| ≤ K ↔ j.natAbs ≤ ⌊K⌋₊ := by
    rw [Nat.le_floor_iff hK]
    have : ((j.natAbs : ℕ) : ℝ) = |(j : ℝ)| := by
      rw [Nat.cast_natAbs]
      simp
    rw [this]
  simp only [modes, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc, not_lt, key]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    refine ⟨h0, ?_, ?_⟩ <;> omega
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, ?_, ?_⟩, ?_⟩ <;> omega

theorem key : type_of% @OMA.S_mo_140095.main := by
  classical
  rintro φ ⟨B, hB, hφ⟩
  refine ⟨3 / 2 * B, by positivity, ?_⟩
  intro R K ω θ hR hRK s t hs ht
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hK : 0 ≤ K := by linarith
  set H := ∑ k ∈ modes ⌊K⌋₊, modeTerm φ R ω θ k with hH
  -- the head is the difference of the two limits
  have hst : s - t = H := by
    have hlim := hs.sub ht
    refine tendsto_nhds_unique hlim ?_
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop ⌊K⌋₊] with N hN
    rw [← Finset.sum_filter_add_sum_filter_not (modes N) (fun (j : ℤ) => K < |(j : ℝ)|),
      split_modes K hK N hN]
    ring
  have hs' : s = H + t := by rw [← hst]; ring
  have hHn : ‖H‖ ≤ 3 / 2 * B * (∑ k ∈ modes ⌊K⌋₊,
      (1 / |(k : ℝ)|) * (1 / ((R : ℝ) * nearInt ((k : ℝ) * ω) + 1))) := by
    rw [hH, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk0 : k ≠ 0 := by
      simp only [modes, Finset.mem_erase] at hk
      exact hk.1
    have hkr : (0 : ℝ) < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk0)
    unfold modeTerm
    rw [norm_mul, norm_mul, norm_mul, norm_phase, mul_one, norm_inv, Complex.norm_natCast]
    have e : ∑ r ∈ Finset.Icc 1 R, phase ((r : ℝ) * (k : ℝ) * ω)
        = ∑ r ∈ Finset.Icc 1 R, phase ((r : ℝ) * ((k : ℝ) * ω)) :=
      Finset.sum_congr rfl fun r _ => by rw [mul_assoc]
    rw [e]
    have h1 := avg_bound R hR ((k : ℝ) * ω)
    have h2 := hφ k hk0
    have hpos : 0 < (R : ℝ) * nearInt ((k : ℝ) * ω) + 1 := by
      have : 0 ≤ nearInt ((k : ℝ) * ω) := abs_nonneg _
      positivity
    calc ‖φ k‖ * ((R : ℝ)⁻¹ * ‖∑ r ∈ Finset.Icc 1 R, phase ((r : ℝ) * ((k : ℝ) * ω))‖)
        ≤ B / |(k : ℝ)| * (3 / 2 * (1 / ((R : ℝ) * nearInt ((k : ℝ) * ω) + 1))) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 3 / 2 * B * (1 / |(k : ℝ)| * (1 / ((R : ℝ) * nearInt ((k : ℝ) * ω) + 1))) := by
          ring
  rw [hs']
  exact (norm_add_le _ _).trans (by linarith)

end OMA.P_mo_140095

theorem OMA.solution : type_of% @OMA.S_mo_140095.main := OMA.P_mo_140095.key
