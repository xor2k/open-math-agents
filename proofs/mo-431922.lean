import OMAStatements.S_mo_431922

open Set MeasureTheory Filter OMA.S_mo_431922
open scoped Topology

-- adapted from `odd_zero` in proofs/mo-293239.lean
private theorem mean_eq_zero_of_even {f : ℝ → ℝ} (hf : Function.Even f) : mean f = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun x => x * f x)
  have hneg (x : ℝ) : f (-x) = f x := hf x
  simp only [hneg, neg_mul, neg_neg, intervalIntegral.integral_neg] at h
  unfold mean
  linarith

private theorem step_even {f : ℝ → ℝ} (hf : Function.Even f) (β : ℝ) :
    Function.Even (step β f) := by
  intro x
  simp only [step, mean_eq_zero_of_even hf, mul_zero, zero_sub, neg_neg, hf x]
  rw [min_comm (-x) x, max_comm (-x) x]

private theorem uniform_density : Density (fun _ => (1 / 2 : ℝ)) := by
  refine ⟨fun _ _ => by norm_num, intervalIntegrable_const, ?_⟩
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

private noncomputable def middleDensity : ℝ → ℝ :=
  (Ioc (1 / 2 : ℝ) (3 / 4)).indicator (fun _ => 4)

private theorem middle_density : Density middleDensity := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    by_cases hx : x ∈ Ioc (1 / 2 : ℝ) (3 / 4)
    · rw [middleDensity, indicator_of_mem hx]
      norm_num
    · rw [middleDensity, indicator_of_notMem hx]
  · have h : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Ioc (1 / 2) (3 / 4)) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    exact (h.integrable_indicator measurableSet_Ioc).intervalIntegrable
  · have hsub : Ioc (1 / 2 : ℝ) (3 / 4) ⊆ Ioc (-1) 1 :=
      Ioc_subset_Ioc (by norm_num) (by norm_num)
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [middleDensity, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
    norm_num [intervalIntegral.integral_const, smul_eq_mul]

private theorem iterate_zero_of_zero (β : ℝ) {f : ℝ → ℝ} {x : ℝ} (hx : f x = 0)
    (n : ℕ) : (step β)^[n] f x = 0 := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply', step, ih, mul_zero]

private theorem weakLimit_false_of_test (β a : ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hs : ∀ x ∈ Ioc (1 / 2 : ℝ) (3 / 4), φ x = 0) (ha : φ a ≠ 0) :
    ¬ WeakLimit β middleDensity a := by
  intro h
  have hzero (n : ℕ) :
      (fun x => φ x * (step β)^[n] middleDensity x) = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ Ioc (1 / 2 : ℝ) (3 / 4)
    · rw [hs x hx, zero_mul]
    · have hz : middleDensity x = 0 := indicator_of_notMem hx _
      rw [iterate_zero_of_zero β hz n, mul_zero]
  have hlim := h φ hφ.continuousOn
  simp only [hzero, intervalIntegral.integral_zero] at hlim
  exact ha (tendsto_nhds_unique hlim tendsto_const_nhds)

private noncomputable def test (x : ℝ) : ℝ :=
  max 0 (1 / 2 - x) + max 0 (x - 3 / 4)

private theorem test_continuous : Continuous test := by
  unfold test
  fun_prop

private theorem test_zero {x : ℝ} (hx : x ∈ Ioc (1 / 2 : ℝ) (3 / 4)) : test x = 0 := by
  rw [test, max_eq_left (sub_nonpos.mpr hx.1.le), max_eq_left (sub_nonpos.mpr hx.2), add_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431922.main) := by
  have he : Function.Even (fun _ : ℝ => (1 / 2 : ℝ)) := fun _ => rfl
  rintro (h | h | h | h)
  · have hs := h (1 / 2) (by norm_num) (by norm_num) _ uniform_density
    rw [mean_eq_zero_of_even (step_even he _), mean_eq_zero_of_even he] at hs
    exact (lt_irrefl _ hs)
  · have hs := h 2 (by norm_num) _ uniform_density
    rw [mean_eq_zero_of_even (step_even he _), mean_eq_zero_of_even he] at hs
    exact (lt_irrefl _ hs)
  · exact weakLimit_false_of_test (1 / 2) 0 test test_continuous (fun _ => test_zero)
      (by norm_num [test, max_def]) (h (1 / 2) (by norm_num) (by norm_num) _ middle_density)
  · exact weakLimit_false_of_test 2 1 test test_continuous (fun _ => test_zero)
      (by norm_num [test, max_def]) (h 2 (by norm_num) _ middle_density)
