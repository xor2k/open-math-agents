import OMAStatements.S_mo_231517

/-!
The binary Liouville number has dyadic approximations whose accuracy keeps a long block of
sampled points close to its first point modulo one. Sine and cosine cannot both have averages
near zero on such a block.
-/

open OMA.S_mo_231517 MeasureTheory Filter
open scoped Nat

namespace OMA.Mo231517

private theorem prefix_lt (ε : ℕ → Bool) (n : ℕ) : bitPrefix ε n < 2 ^ n := by
  induction n with
  | zero => simp [bitPrefix]
  | succ n ih =>
    simp only [bitPrefix, Finset.sum_range_succ] at *
    rw [pow_succ]
    split <;> omega

private theorem prefix_add (ε : ℕ → Bool) {a i : ℕ} (h : a ≤ i) :
    ∃ q : ℕ, bitPrefix ε i = bitPrefix ε a + 2 ^ a * q := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih
    have hstep : bitPrefix ε (a + (j + 1)) =
        bitPrefix ε (a + j) + (if ε (a + j) then 2 ^ (a + j) else 0) := by
      rw [show a + (j + 1) = (a + j) + 1 by omega]
      exact Finset.sum_range_succ _ _
    rw [hstep, hq]
    by_cases he : ε (a + j) = true
    · refine ⟨q + 2 ^ j, ?_⟩
      simp [he, pow_add, Nat.mul_add, Nat.add_assoc]
    · exact ⟨q, by simp [he]⟩

private noncomputable def rotation : ℝ := liouvilleNumber 2

private theorem block_estimate (f : ℝ → ℝ)
    (periodic : Function.Periodic f 1) (bounded : ∀ t, |f t| ≤ 1)
    (lipschitz : ∀ s t, |f s - f t| ≤ 8 * |s - t|)
    (ε : ℕ → Bool) (x : ℝ) (k : ℕ) :
    let a := (k + 2)!
    let N := a + k * a
    |weightedAverage rotation f ε x N - f (x + (bitPrefix ε a : ℝ) * rotation)| ≤
      10 / (k + 1 : ℝ) := by
  dsimp only
  let a := (k + 2)!
  let N := a + k * a
  let r := LiouvilleNumber.remainder 2 (k + 2)
  let y := x + (bitPrefix ε a : ℝ) * rotation
  let g := fun i : ℕ => f (x + (bitPrefix ε i : ℝ) * rotation)
  change |weightedAverage rotation f ε x N - f y| ≤ _
  have ha : 0 < (a : ℝ) := by dsimp [a]; positivity
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hk : 0 < (k + 1 : ℝ) := by positivity
  have hN_eq : (N : ℝ) = (k + 1 : ℝ) * a := by
    push_cast [N]
    ring
  -- The partial sum has denominator 2^a, and the remainder is small on the scale of 2^N.
  obtain ⟨p, hp⟩ := LiouvilleNumber.partialSum_eq_rat (m := 2) (by decide) (k + 2)
  have hrotation : rotation = (p : ℝ) / 2 ^ a + r := by
    have hs := LiouvilleNumber.partialSum_add_remainder (m := 2) (by norm_num) (k + 2)
    rw [show LiouvilleNumber.partialSum 2 (k + 2) = (p : ℝ) / 2 ^ a by
      simpa [a] using hp] at hs
    exact hs.symm
  have hr : 0 ≤ r := (LiouvilleNumber.remainder_pos (by norm_num) (k + 2)).le
  have hr_lt : r < 1 / ((2 : ℝ) ^ a) ^ (k + 2) :=
    LiouvilleNumber.remainder_lt (k + 2) (by norm_num)
  have hpow : (2 : ℝ) ^ N * 2 ^ a = (2 ^ a) ^ (k + 2) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    dsimp [N]
    ring
  have hka : k + 1 ≤ a := by
    exact (by omega : k + 1 ≤ k + 2).trans (Nat.self_le_factorial _)
  have hdenom : (k + 1 : ℝ) ≤ (2 : ℝ) ^ a := by
    exact_mod_cast hka.trans (Nat.lt_two_pow_self (n := a)).le
  have hr_small : r * (2 : ℝ) ^ N ≤ 1 / (k + 1 : ℝ) := by
    calc
      r * (2 : ℝ) ^ N ≤ (1 / ((2 : ℝ) ^ a) ^ (k + 2)) * 2 ^ N := by gcongr
      _ = 1 / (2 : ℝ) ^ a := by rw [← hpow]; field_simp
      _ ≤ 1 / (k + 1 : ℝ) := by gcongr
  -- On the tail, the rational part of the displacement is an integer.
  have hlate : ∀ i, a ≤ i → i < N → |g i - f y| ≤ 8 / (k + 1 : ℝ) := by
    intro i hai hiN
    obtain ⟨q, hq⟩ := prefix_add ε hai
    let d := (2 : ℝ) ^ a * (q : ℝ)
    have hq' : (bitPrefix ε i : ℝ) = (bitPrefix ε a : ℝ) + d := by
      dsimp [d]
      exact_mod_cast hq
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hd_le : d ≤ (2 : ℝ) ^ N := by
      have hb : (bitPrefix ε i : ℝ) < (2 : ℝ) ^ i := by exact_mod_cast prefix_lt ε i
      have hpows : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hiN.le
      rw [hq'] at hb
      linarith [Nat.cast_nonneg (α := ℝ) (bitPrefix ε a)]
    have hmul : d * ((p : ℝ) / 2 ^ a) = ((q * p : ℕ) : ℝ) := by
      push_cast [d]
      field_simp
    have hd_rotation : d * rotation = d * r + ((q * p : ℕ) : ℝ) := by
      rw [hrotation, mul_add, hmul, add_comm]
    have hshift : x + (bitPrefix ε i : ℝ) * rotation = y + d * r + ((q * p : ℕ) : ℝ) := by
      rw [hq', add_mul, hd_rotation]
      dsimp [y]
      ring
    have hperiod : f (y + d * r + ((q * p : ℕ) : ℝ)) = f (y + d * r) := by
      simpa only [mul_one] using periodic.nat_mul (q * p) (y + d * r)
    calc
      |g i - f y| = |f (y + d * r) - f y| := by simp only [g, hshift, hperiod]
      _ ≤ 8 * |y + d * r - y| := lipschitz _ _
      _ = 8 * (r * d) := by
        rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hd hr), mul_comm d r]
      _ ≤ 8 * (1 / (k + 1 : ℝ)) := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hd_le hr).trans hr_small
      _ = 8 / (k + 1 : ℝ) := by ring
  -- The first a terms contribute at most 2a to the sum of absolute differences.
  have hearly : ∀ i, |g i - f y| ≤ 2 := by
    intro i
    calc
      |g i - f y| ≤ |g i| + |f y| := abs_sub _ _
      _ ≤ 2 := by linarith [bounded (x + (bitPrefix ε i : ℝ) * rotation), bounded y]
  have hsum₁ : ∑ i ∈ Finset.range a, |g i - f y| ≤ (a : ℝ) * 2 := by
    simpa using Finset.sum_le_sum (s := Finset.range a) (fun i _ => hearly i)
  have hsum₂ : ∑ j ∈ Finset.range (k * a), |g (a + j) - f y| ≤
      ((k * a : ℕ) : ℝ) * (8 / (k + 1 : ℝ)) := by
    have hterm : ∀ j ∈ Finset.range (k * a), |g (a + j) - f y| ≤ 8 / (k + 1 : ℝ) := by
      intro j hj
      exact hlate _ (by omega) (Nat.add_lt_add_left (Finset.mem_range.mp hj) a)
    simpa using Finset.sum_le_sum hterm
  have havg : weightedAverage rotation f ε x N - f y =
      (∑ i ∈ Finset.range N, (g i - f y)) / (N : ℝ) := by
    rw [weightedAverage, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change _ = ((∑ i ∈ Finset.range N, g i) - (N : ℝ) * f y) / (N : ℝ)
    field_simp [hN.ne']
    rfl
  rw [havg, abs_div, abs_of_pos hN]
  apply (div_le_iff₀ hN).2
  calc
    |∑ i ∈ Finset.range N, (g i - f y)| ≤ ∑ i ∈ Finset.range N, |g i - f y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (a : ℝ) * 2 + ((k * a : ℕ) : ℝ) * (8 / (k + 1 : ℝ)) := by
      change (∑ i ∈ Finset.range (a + k * a), |g i - f y|) ≤ _
      rw [Finset.sum_range_add]
      exact add_le_add hsum₁ (by simpa only [add_comm a] using hsum₂)
    _ ≤ (10 / (k + 1 : ℝ)) * (N : ℝ) := by
      rw [hN_eq, Nat.cast_mul]
      field_simp
      nlinarith

private theorem scaled_lipschitz (g : ℝ → ℝ)
    (hg : ∀ s t, |g s - g t| ≤ |s - t|) (s t : ℝ) :
    |g (2 * Real.pi * s) - g (2 * Real.pi * t)| ≤ 8 * |s - t| := by
  calc
    _ ≤ |2 * Real.pi * s - 2 * Real.pi * t| := hg _ _
    _ = 2 * Real.pi * |s - t| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    _ ≤ _ := by gcongr; linarith [Real.pi_lt_four]

private theorem not_main : ¬ (type_of% @OMA.S_mo_231517.main) := by
  intro hmain
  let s : ℝ → ℝ := fun x => Real.sin (2 * Real.pi * x)
  let c : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * x)
  let μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hirr : Irrational rotation :=
    (liouville_liouvilleNumber (m := 2) le_rfl).irrational
  have hsin : Function.Periodic s 1 := by
    intro x
    simp [s, mul_add, Real.sin_add_two_pi]
  have hcos : Function.Periodic c 1 := by
    intro x
    simp [c, mul_add, Real.cos_add_two_pi]
  have hintegrable (f : ℝ → ℝ) (hf : Continuous f) :
      IntegrableOn f (Set.Ico (0 : ℝ) 1) :=
    (hf.continuousOn.integrableOn_Icc :
      IntegrableOn f (Set.Icc (0 : ℝ) 1)).mono_set Set.Ico_subset_Icc_self
  have hs_integrable : IntegrableOn s (Set.Ico (0 : ℝ) 1) :=
    hintegrable _ (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hc_integrable : IntegrableOn c (Set.Ico (0 : ℝ) 1) :=
    hintegrable _ (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hs_integral : ∫ t, s t ∂μ = 0 := by
    change (∫ t in Set.Ico (0 : ℝ) 1, s t) = 0
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    change (∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t)) = 0
    rw [intervalIntegral.integral_comp_mul_left _ hpi]
    simp
  have hc_integral : ∫ t, c t ∂μ = 0 := by
    change (∫ t in Set.Ico (0 : ℝ) 1, c t) = 0
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    change (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t)) = 0
    rw [intervalIntegral.integral_comp_mul_left _ hpi]
    simp
  have hs := hmain rotation hirr s hsin hs_integrable
  have hc := hmain rotation hirr c hcos hc_integrable
  change ∀ᵐ ε ∂coinLaw, ∀ᵐ x ∂μ,
    Tendsto (weightedAverage rotation s ε x) atTop (nhds (∫ t, s t ∂μ)) at hs
  change ∀ᵐ ε ∂coinLaw, ∀ᵐ x ∂μ,
    Tendsto (weightedAverage rotation c ε x) atTop (nhds (∫ t, c t ∂μ)) at hc
  rw [hs_integral] at hs
  rw [hc_integral] at hc
  let : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance
  have : (ae μ).NeBot := ae_neBot.mpr (Measure.measure_univ_pos.mp (by simp [μ, Real.volume_Ico]))
  obtain ⟨ε, hεs, hεc⟩ := (hs.and hc).exists
  obtain ⟨x, hxs, hxc⟩ := (hεs.and hεc).exists
  obtain ⟨ns, hns⟩ := Metric.tendsto_atTop.mp hxs (1 / 4) (by norm_num)
  obtain ⟨nc, hnc⟩ := Metric.tendsto_atTop.mp hxc (1 / 4) (by norm_num)
  let k := max (max ns nc) 40
  let a := (k + 2)!
  let N := a + k * a
  let y := x + (bitPrefix ε a : ℝ) * rotation
  have hkN : k ≤ N := by
    have ha : 0 < a := Nat.factorial_pos _
    exact (Nat.le_mul_of_pos_right k ha).trans (Nat.le_add_left _ _)
  have hnsN : ns ≤ N := ((le_max_left ns nc).trans (le_max_left _ _)).trans hkN
  have hncN : nc ≤ N := ((le_max_right ns nc).trans (le_max_left _ _)).trans hkN
  have herror : 10 / (k + 1 : ℝ) ≤ 1 / 4 := by
    have hk : (40 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right (max ns nc) 40
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hsmall (f : ℝ → ℝ)
      (havg : |weightedAverage rotation f ε x N| < 1 / 4)
      (hblock : |weightedAverage rotation f ε x N - f y| ≤ 10 / (k + 1 : ℝ)) :
      |f y| < 1 / 2 := by
    calc
      |f y| = |weightedAverage rotation f ε x N -
          (weightedAverage rotation f ε x N - f y)| := by rw [sub_sub_cancel]
      _ ≤ |weightedAverage rotation f ε x N| +
          |weightedAverage rotation f ε x N - f y| := abs_sub _ _
      _ < 1 / 2 := by linarith [hblock.trans herror]
  have hsy : |s y| < 1 / 2 := hsmall s
    (by simpa only [Real.dist_eq, sub_zero] using hns N hnsN)
    (block_estimate s hsin (fun _ => Real.abs_sin_le_one _)
      (scaled_lipschitz _ Real.abs_sin_sub_sin_le) ε x k)
  have hcy : |c y| < 1 / 2 := hsmall c
    (by simpa only [Real.dist_eq, sub_zero] using hnc N hncN)
    (block_estimate c hcos (fun _ => Real.abs_cos_le_one _)
      (scaled_lipschitz _ Real.abs_cos_sub_cos_le) ε x k)
  have hsq (z : ℝ) (hz : |z| < 1 / 2) : z ^ 2 < 1 / 4 := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hz
    nlinarith [mul_pos (show 0 < 1 / 2 + z by linarith) (sub_pos.mpr h₂)]
  have hunit : s y ^ 2 + c y ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  linarith [hsq _ hsy, hsq _ hcy]

end OMA.Mo231517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231517.main) := OMA.Mo231517.not_main
