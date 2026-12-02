import OMAStatements.S_mo_146323

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

universe u

namespace OMA.Mo146323

open OMA.S_mo_146323

private noncomputable def gaussianPaths : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

private instance : IsProbabilityMeasure gaussianPaths := by
  unfold gaussianPaths
  infer_instance

private lemma gaussianPaths_map (n : ℕ) :
    gaussianPaths.map (fun ω => ω n) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ n

-- The coordinate n of this sequence represents time n - 1.
private noncomputable def trajectory (a : ℝ) (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a
  | n + 2 => 2 * trajectory a ω n + ω n

private lemma measurable_trajectory (a : ℝ) (n : ℕ) :
    Measurable (fun ω => trajectory a ω n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => exact measurable_const
    | n + 2 =>
      simp only [trajectory]
      exact (measurable_const.mul (ih n (by omega))).add (measurable_pi_apply n)

private noncomputable def state (a : ℝ) (i : ℤ) (ω : ℕ → ℝ) : ℝ :=
  trajectory a ω (i + 1).toNat

private noncomputable def coefficients (j : ℕ) : ℝ :=
  if j = 2 then 2 else 0

private lemma predictor_eq (X : ℤ → (ℕ → ℝ) → ℝ) (i : ℤ) (ω : ℕ → ℝ) :
    predictor 2 coefficients X i ω = 2 * X (i - 2) ω := by
  have h : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  norm_num [predictor, coefficients, h]

private lemma recursion (a : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    state a ((n : ℤ) + 1) ω = predictor 2 coefficients (state a) ((n : ℤ) + 1) ω + ω n := by
  rw [predictor_eq]
  have h₁ : (((n : ℤ) + 1) + 1).toNat = n + 2 := by omega
  have h₂ : (((n : ℤ) + 1) - 2 + 1).toNat = n := by omega
  simp only [state, h₁, h₂, trajectory]

private noncomputable def numerator (a : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, ω j * trajectory a ω (j + 1)

private noncomputable abbrev denominator (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))

private lemma normalized_eq (a : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    normalizedSum 2 coefficients (state a) 1 n ω = numerator a n ω / denominator n := by
  unfold normalizedSum numerator
  congr 1
  have hI : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j hj
  have h₁ : ((1 + j : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
  have h₂ : (((j : ℤ) + 1) - 1 + 1).toNat = j + 1 := by omega
  rw [h₁, recursion, add_sub_cancel_left]
  simp only [state, h₂, Nat.cast_one]

-- Reflecting the odd-time innovations reverses each lag-one product.
private noncomputable def reflect (ω : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * ω n

private lemma reflect_preserves : MeasurePreserving reflect gaussianPaths gaussianPaths := by
  refine ⟨measurable_pi_iff.2 (fun n => measurable_const.mul (measurable_pi_apply n)), ?_⟩
  unfold gaussianPaths reflect
  rw [Measure.infinitePi_map_pi _ (f := fun n x => (-1 : ℝ) ^ (n + 1) * x)
    (fun _ => by fun_prop)]
  congr 1
  funext n
  rcases neg_one_pow_eq_or ℝ (n + 1) with h | h
  · simp [h, Measure.map_id']
  · simpa [h] using (gaussianReal_map_neg (μ := 0) (v := 1))

private lemma trajectory_reflect (a : ℝ) (ω : ℕ → ℝ) (n : ℕ) :
    trajectory a (reflect ω) n = (-1 : ℝ) ^ (n + 1) * trajectory a ω n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => norm_num [trajectory]
    | n + 2 =>
      simp only [trajectory, reflect, ih n (by omega)]
      rw [show n + 2 + 1 = n + 1 + 2 by omega, pow_add _ (n + 1) 2]
      ring

private lemma numerator_reflect (a : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    numerator a n (reflect ω) = -numerator a n ω := by
  unfold numerator
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [trajectory_reflect]
  simp only [reflect, pow_succ (-1 : ℝ) (j + 1)]
  rcases neg_one_pow_eq_or ℝ (j + 1) with h | h <;> rw [h] <;> ring

private lemma eventually_denominator :
    ∀ᶠ n : ℕ in atTop, 0 < denominator n ∧ denominator n ≤ (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_gt_atTop 1, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn₀
  refine ⟨Real.sqrt_pos.2 (mul_pos hnR (Real.log_pos hn)), ?_⟩
  apply (Real.sqrt_le_iff).2
  refine ⟨hnR.le, ?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    ((Real.log_le_self (by linarith)).trans (Real.log_le_self hnR.le)) hnR.le

private lemma eventually_linear_bound (a : ℝ)
    (h : type_of% @OMA.S_mo_146323.main.{u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂gaussianPaths,
      ∀ᶠ n : ℕ in atTop, |numerator a n ω| ≤ C * n := by
  let μ : Measure (ULift.{u} (ℕ → ℝ)) := gaussianPaths.map ULift.up
  have hup : MeasurePreserving ULift.up gaussianPaths μ := ⟨measurable_up, rfl⟩
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hup.measurable.aemeasurable
  let ε (n : ℕ) (ω : ULift.{u} (ℕ → ℝ)) := ω.down n
  have hε (n : ℕ) : Measurable (ε n) := (measurable_pi_apply n).comp measurable_down
  have hεmap (n : ℕ) : μ.map (ε n) = gaussianReal 0 1 := by
    rw [← hup.map_eq, Measure.map_map (hε n) hup.measurable]
    exact gaussianPaths_map n
  have hindep : iIndepFun ε μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hε]
    simp only [hεmap]
    rw [← hup.map_eq, Measure.map_map (measurable_pi_iff.2 hε) hup.measurable]
    exact Measure.map_id
  let X (i : ℤ) := state a i ∘ (ULift.down : ULift.{u} (ℕ → ℝ) → ℕ → ℝ)
  have hX (i : ℤ) : Measurable (X i) :=
    (measurable_trajectory a _).comp measurable_down
  have hrec (n : ℕ) (ω : ULift.{u} (ℕ → ℝ)) :
      X ((n : ℤ) + 1) ω = predictor 2 coefficients X ((n : ℤ) + 1) ω + ε n ω :=
    recursion a n ω.down
  obtain ⟨c, hc, hlimLift⟩ := h _ μ 2 coefficients X ε (by decide) hX hε hindep
    hεmap hrec 1 (by decide)
  have hlim : ∀ᵐ ω ∂gaussianPaths,
      limsup (fun n : ℕ => (normalizedSum 2 coefficients (state a) 1 n ω : EReal)) atTop
        = (c : EReal) :=
    hup.quasiMeasurePreserving.ae hlimLift
  have hupper : ∀ᵐ ω ∂gaussianPaths, ∀ᶠ n : ℕ in atTop,
      normalizedSum 2 coefficients (state a) 1 n ω < c + 1 := by
    filter_upwards [hlim] with ω hω
    have hlt : limsup (fun n : ℕ => (normalizedSum 2 coefficients (state a) 1 n ω : EReal))
        atTop < ((c + 1 : ℝ) : EReal) := by
      rw [hω, EReal.coe_lt_coe_iff]
      linarith
    exact (eventually_lt_of_limsup_lt hlt).mono fun _ hn => EReal.coe_lt_coe_iff.mp hn
  refine ⟨c + 1, by linarith, ?_⟩
  filter_upwards [hupper, reflect_preserves.quasiMeasurePreserving.ae hupper] with ω hω hω'
  filter_upwards [hω, hω', eventually_denominator] with n hn hn' hd
  rw [normalized_eq] at hn hn'
  rw [numerator_reflect, neg_div] at hn'
  calc
    |numerator a n ω| = |numerator a n ω / denominator n| * denominator n := by
      rw [abs_div, abs_of_pos hd.1, div_mul_cancel₀ _ (ne_of_gt hd.1)]
    _ ≤ (c + 1) * n := mul_le_mul (abs_le.2 ⟨by linarith, hn.le⟩) hd.2 hd.1.le (by linarith)

private lemma trajectory_difference (n : ℕ) (ω : ℕ → ℝ) :
    trajectory 1 ω (2 * n + 1) - trajectory 0 ω (2 * n + 1) = (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [trajectory]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
    simp only [trajectory, pow_succ]
    linarith

private lemma ae_even_not_tendsto_zero :
    ¬ (∀ᵐ ω ∂gaussianPaths, Tendsto (fun n : ℕ => ω (2 * n)) atTop (𝓝 0)) := by
  intro h
  have hm := tendstoInMeasure_of_tendsto_ae (g := fun _ : ℕ → ℝ => (0 : ℝ))
    (fun n => (measurable_pi_apply (2 * n)).aestronglyMeasurable) h
  have ht := tendstoInMeasure_iff_norm.mp hm 1 zero_lt_one
  simp only [sub_zero, Real.norm_eq_abs] at ht
  let A : Set ℝ := {x | 1 ≤ |x|}
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_id.abs
  have hmap (n : ℕ) : gaussianPaths {ω | 1 ≤ |ω (2 * n)|} = gaussianReal 0 1 A := by
    change gaussianPaths ((fun ω : ℕ → ℝ => ω (2 * n)) ⁻¹' A) = _
    rw [← Measure.map_apply (measurable_pi_apply (2 * n)) hA, gaussianPaths_map]
  simp only [hmap] at ht
  have hconst : Tendsto (fun _ : ℕ => gaussianReal 0 1 A) atTop (𝓝 (gaussianReal 0 1 A)) :=
    tendsto_const_nhds
  have hz : gaussianReal 0 1 A = 0 := tendsto_nhds_unique hconst ht
  have hvol : volume A = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
  have hsubset : Set.Ioo (1 : ℝ) 2 ⊆ A := fun x hx => hx.1.le.trans (le_abs_self x)
  have hzero := measure_mono_null hsubset hvol
  norm_num [Real.volume_Ioo] at hzero

private lemma abs_sub_bound (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa using abs_sub_le x 0 y

end OMA.Mo146323

-- The two initial states 0 and 1 separate exponentially at even times under the same
-- innovations, so their lag-one sums cannot both have finite limsup after normalization.
open OMA.Mo146323 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146323.main) := by
  intro h
  obtain ⟨C₀, hC₀, h₀⟩ := eventually_linear_bound 0 h
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_linear_bound 1 h
  apply ae_even_not_tendsto_zero
  filter_upwards [h₀, h₁] with ω hω₀ hω₁
  have heven : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have hbound : ∀ᶠ n : ℕ in atTop,
      |ω (2 * n)| ≤ (C₀ + C₁) * (4 * (n : ℝ) + 1) / (2 : ℝ)^n := by
    filter_upwards [heven.eventually hω₀, heven.eventually hω₁,
      hodd.eventually hω₀, hodd.eventually hω₁] with n h₀e h₁e h₀o h₁o
    apply (le_div_iff₀ (by positivity)).2
    have hstep (a : ℝ) : numerator a (2 * n + 1) ω - numerator a (2 * n) ω =
        ω (2 * n) * trajectory a ω (2 * n + 1) := by
      simp [numerator, Finset.sum_range_succ]
    have heq : ω (2 * n) * (2 : ℝ)^n =
        (numerator 1 (2 * n + 1) ω - numerator 1 (2 * n) ω) -
        (numerator 0 (2 * n + 1) ω - numerator 0 (2 * n) ω) := by
      rw [hstep, hstep, ← mul_sub, trajectory_difference]
    rw [← abs_of_pos (show 0 < (2 : ℝ)^n by positivity), ← abs_mul, heq]
    calc
      _ ≤ |numerator 1 (2 * n + 1) ω - numerator 1 (2 * n) ω| +
          |numerator 0 (2 * n + 1) ω - numerator 0 (2 * n) ω| := abs_sub_bound _ _
      _ ≤ (|numerator 1 (2 * n + 1) ω| + |numerator 1 (2 * n) ω|) +
          (|numerator 0 (2 * n + 1) ω| + |numerator 0 (2 * n) ω|) :=
        add_le_add (abs_sub_bound _ _) (abs_sub_bound _ _)
      _ ≤ _ := by
        push_cast at h₀e h₁e h₀o h₁o
        linarith
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℝ)^n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have hconst : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ)^n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  simpa [add_div, mul_div_assoc] using ((hlin.const_mul 4).add hconst).const_mul (C₀ + C₁)
