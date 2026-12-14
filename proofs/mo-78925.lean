import OMAStatements.S_mo_78925

open Real MeasureTheory Set Filter Topology
open OMA.S_mo_78925

namespace OMA.DisproofHelpers

noncomputable def S (τ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..π, kernel π τ (π / 2) y

noncomputable def mode (τ : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  exp (-(((n : ℝ) + 1) ^ 2 * τ)) * sin (((n : ℝ) + 1) * (π / 2)) *
    sin (((n : ℝ) + 1) * y)

noncomputable def a (τ : ℝ) (k : ℕ) : ℝ :=
  2 * exp (-((2 * (k : ℝ) + 1) ^ 2 * τ)) / (2 * (k : ℝ) + 1)

lemma mode_bound {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (y : ℝ) :
    ‖mode τ n y‖ ≤ exp (-τ) ^ (n + 1) := by
  rw [mode, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ exp (-(((n : ℝ) + 1) ^ 2 * τ)) * 1 * 1 := by
      gcongr <;> apply abs_sin_le_one
    _ ≤ exp (-τ) ^ (n + 1) := by
      rw [mul_one, mul_one, ← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      have h : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h hτ.le]

lemma mode_sum {τ : ℝ} (hτ : 0 < τ) :
    HasSum (fun n => ∫ y in (0 : ℝ)..π, mode τ n y)
      (∫ y in (0 : ℝ)..π, ∑' n, mode τ n y) := by
  have hg : Summable (fun n : ℕ => exp (-τ) ^ (n + 1)) := by
    have h := summable_geometric_of_lt_one (exp_pos (-τ)).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ))
    simpa only [pow_succ'] using h.mul_left (exp (-τ))
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := mode τ) (fun n _ => exp (-τ) ^ (n + 1)) ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (by unfold mode; fun_prop : Continuous (mode τ n)).aestronglyMeasurable
  · exact fun n => ae_of_all _ fun y _ => mode_bound hτ n y
  · exact ae_of_all _ fun _ _ => hg
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun y _ =>
      (Summable.of_norm_bounded hg (fun n => mode_bound hτ n y)).hasSum

lemma mode_integral (τ : ℝ) (n : ℕ) :
    (∫ y in (0 : ℝ)..π, mode τ n y) =
      exp (-(((n : ℝ) + 1) ^ 2 * τ)) * sin (((n : ℝ) + 1) * (π / 2)) *
        ((1 - (-1 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcos := cos_nat_mul_pi (n + 1)
  push_cast at hcos
  unfold mode
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y => sin y) hn, integral_sin,
    mul_zero, cos_zero, smul_eq_mul, hcos]
  ring

lemma odd_integral (τ : ℝ) (k : ℕ) :
    (∫ y in (0 : ℝ)..π, mode τ (2 * k + 1) y) = 0 := by
  have h : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    norm_num
  rw [mode_integral, h, sub_self, zero_div, mul_zero]

lemma even_integral (τ : ℝ) (k : ℕ) :
    (∫ y in (0 : ℝ)..π, mode τ (2 * k) y) = (-1 : ℝ) ^ k * a τ k := by
  have h : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [mode_integral, h]
  push_cast
  rw [show (2 * (k : ℝ) + 1) * (π / 2) = π / 2 + k * π by ring,
    sin_add_nat_mul_pi, sin_pi_div_two, a]
  ring

lemma S_series {τ : ℝ} (hτ : 0 < τ) :
    ∃ z : ℝ, HasSum (fun k : ℕ => (-1 : ℝ) ^ k * a τ k) z ∧ S τ = (2 / π) * z := by
  let v : ℕ → ℝ := fun n => ∫ y in (0 : ℝ)..π, mode τ n y
  have hv : HasSum v (∫ y in (0 : ℝ)..π, ∑' n, mode τ n y) := mode_sum hτ
  have he : Summable (fun k => v (2 * k)) := by
    have hi : Function.Injective (fun k : ℕ => 2 * k) := by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hij
    exact hv.summable.comp_injective hi
  have ho : (fun k => v (2 * k + 1)) = fun _ : ℕ => (0 : ℝ) :=
    funext (odd_integral τ)
  have hos : Summable (fun k => v (2 * k + 1)) := by rw [ho]; exact summable_zero
  refine ⟨∑' k, v (2 * k), ?_, ?_⟩
  · rw [← show (fun k => v (2 * k)) = (fun k => (-1 : ℝ) ^ k * a τ k) from
      funext (even_integral τ)]
    exact he.hasSum
  · have hk : ∀ y, kernel π τ (π / 2) y = (2 / π) * ∑' n, mode τ n y := by
      intro y
      simp [kernel, hτ, Real.pi_ne_zero, mode]
    simp_rw [S, hk]
    rw [intervalIntegral.integral_const_mul, ← hv.tsum_eq,
      ← tsum_even_add_odd (f := v) he hos, ho, tsum_zero, add_zero]

lemma a_antitone {τ : ℝ} (hτ : 0 < τ) : Antitone (a τ) := by
  intro i j hij
  have h : 2 * (i : ℝ) + 1 ≤ 2 * (j : ℝ) + 1 := by gcongr
  unfold a
  refine div_le_div₀ (by positivity) ?_ (by positivity) h
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  gcongr

lemma bounds {τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1) :
    (2 / π) * exp (-1) ≤ S τ ∧ S τ ≤ (2 / π) * 2 := by
  obtain ⟨z, hz, he⟩ := S_series hτ
  have hl := (a_antitone hτ).alternating_series_le_tendsto hz.tendsto_sum_nat 1
  have hu := (a_antitone hτ).tendsto_le_alternating_series hz.tendsto_sum_nat 0
  have h0 : a τ 0 = 2 * exp (-τ) := by simp [a]
  have h1 : a τ 1 = 2 * exp (-(9 * τ)) / 3 := by
    unfold a
    norm_num
  have lo : a τ 0 - a τ 1 ≤ z := by
    simpa [Finset.sum_range_succ, sub_eq_add_neg] using hl
  have hi : z ≤ a τ 0 := by simpa using hu
  rw [he]
  have hp : 0 ≤ 2 / π := by positivity
  constructor
  · apply mul_le_mul_of_nonneg_left _ hp
    have h9 : exp (-(9 * τ)) ≤ exp (-τ) := exp_le_exp.mpr (by linarith)
    have h2 : exp (-1) ≤ exp (-τ) := exp_le_exp.mpr (by linarith)
    linarith [exp_pos (-τ)]
  · apply mul_le_mul_of_nonneg_left _ hp
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hτ.le)]

lemma compare {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    ‖S (t - s)‖ ≤ (2 / exp (-1)) * ‖S (1 - s)‖ := by
  have h1 := (bounds (show 0 < 1 - s by linarith) (by linarith)).1
  have hu : ‖S (t - s)‖ ≤ (2 / π) * 2 := by
    rcases hst.eq_or_lt with he | h
    · simp [← he, S, kernel]
      positivity
    · have hb := bounds (sub_pos.mpr h) (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hb.1)]
      exact hb.2
  calc
    _ ≤ (2 / π) * 2 := hu
    _ = (2 / exp (-1)) * ((2 / π) * exp (-1)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (by positivity)

lemma impossible (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, 0 < t → (∫ s in Ioc 0 t, f s * S (t - s)) = 1) : False := by
  let g : ℝ → ℝ := fun s => (2 / exp (-1)) * ‖f s * S (1 - s)‖
  have h1 : IntegrableOn (fun s => f s * S (1 - s)) (Ioc 0 1) volume := by
    by_contra hn
    have he := hf 1 zero_lt_one
    rw [integral_undef hn] at he
    exact zero_ne_one he
  have hg : IntegrableOn g (Icc 0 1) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact h1.norm.const_mul _
  have hc := intervalIntegral.continuousOn_primitive hg
  have hlim : Tendsto (fun t => ∫ s in Ioc 0 t, g s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hc 0 (left_mem_Icc.mpr zero_le_one)
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at h
    simp only [Ioc_self, setIntegral_empty] at h
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlo : (1 : ℝ) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    have hsub : Ioc (0 : ℝ) t ⊆ Icc 0 1 := fun s hs =>
      ⟨hs.1.le, hs.2.trans (le_of_lt ht')⟩
    calc
      (1 : ℝ) = ‖∫ s in Ioc 0 t, f s * S (t - s)‖ := by rw [hf t ht, norm_one]
      _ ≤ ∫ s in Ioc 0 t, g s := by
        refine MeasureTheory.norm_integral_le_of_norm_le (hg.mono_set hsub) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        change ‖f s * S (t - s)‖ ≤ (2 / exp (-1)) * ‖f s * S (1 - s)‖
        rw [norm_mul, norm_mul, mul_left_comm (2 / exp (-1))]
        exact mul_le_mul_of_nonneg_left (compare hs.1 hs.2 ht') (norm_nonneg _)
  exact (not_le_of_gt zero_lt_one) hlo

end OMA.DisproofHelpers

open OMA.DisproofHelpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78925.main) := by
  intro h
  obtain ⟨f, hf⟩ := h π pi_pos (π / 2) (by positivity) (half_lt_self pi_pos)
  apply impossible f
  intro t ht
  have he := hf t ht
  simp_rw [intervalIntegral.integral_const_mul] at he
  rw [intervalIntegral.integral_of_le ht.le] at he
  exact he
