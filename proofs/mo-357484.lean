import OMAStatements.S_mo_357484

open OMA.S_mo_357484
open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace Mo357484

noncomputable def p : Measure (Fin 3) :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 +
    (ENNReal.ofReal (1 / 8) • Measure.dirac 1 + ENNReal.ofReal (1 / 8) • Measure.dirac 2)

instance : IsProbabilityMeasure p := by
  constructor
  simp only [p, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

def v : Fin 3 → ℝ := Fin.cases 0 (Fin.cases 2 (fun _ => -2))

@[simp] lemma v_zero : v 0 = 0 := rfl
@[simp] lemma v_one : v 1 = 2 := rfl
@[simp] lemma v_two : v 2 = -2 := rfl

def x (n : ℕ) (w : Fin 3) (_ : Fin n) : ℝ := v w

lemma integrable_finite (f : Fin 3 → ℝ) (μ : Measure (Fin 3)) [IsFiniteMeasure μ] :
    Integrable f μ := by
  have hf : Measurable f := Measurable.of_discrete
  apply Integrable.of_bound hf.aestronglyMeasurable (|f 0| + |f 1| + |f 2|)
  filter_upwards with w
  fin_cases w
  · change |f 0| ≤ _
    linarith [abs_nonneg (f 1), abs_nonneg (f 2)]
  · change |f 1| ≤ _
    linarith [abs_nonneg (f 0), abs_nonneg (f 2)]
  · change |f 2| ≤ _
    linarith [abs_nonneg (f 0), abs_nonneg (f 1)]

lemma integral_p (f : Fin 3 → ℝ) :
    (∫ w, f w ∂p) = (3 / 4 : ℝ) * f 0 + ((1 / 8 : ℝ) * f 1 + (1 / 8 : ℝ) * f 2) := by
  have hi (w : Fin 3) (r : ℝ) : Integrable f (ENNReal.ofReal r • Measure.dirac w) :=
    (integrable_finite f (Measure.dirac w)).smul_measure ENNReal.ofReal_ne_top
  rw [p, integral_add_measure (hi _ _) ((hi _ _).add_measure (hi _ _)),
    integral_add_measure (hi _ _) (hi _ _)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 3 / 4 by norm_num)]

lemma tail_of_bound (f : Fin 3 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ w, |f w| ≤ B) :
    TailBound p f (1 / (2 * (1 + B ^ 2))) := by
  intro t ht
  by_cases h : t ≤ B
  · have hs : t ^ 2 ≤ B ^ 2 := by nlinarith
    have hc : 0 < 2 * (1 + B ^ 2) := by positivity
    have hb : (1 / (2 * (1 + B ^ 2))) * t ^ 2 ≤ 1 / 2 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hc]
      linarith
    have he := Real.add_one_le_exp (-((1 / (2 * (1 + B ^ 2))) * t ^ 2))
    calc
      p {w | t ≤ |f w|} ≤ p Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hempty : {w | t ≤ |f w|} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact h (le_trans hw (hf w))
    simp [hempty]

lemma abs_v (w : Fin 3) : |v w| = 0 ∨ |v w| = 2 := by
  fin_cases w
  · change |v 0| = 0 ∨ |v 0| = 2
    norm_num
  · change |v 1| = 0 ∨ |v 1| = 2
    norm_num
  · change |v 2| = 0 ∨ |v 2| = 2
    norm_num

lemma v_bound (w : Fin 3) : |v w| ≤ 2 := by
  rcases abs_v w with h | h
  · rw [h]
    norm_num
  · rw [h]

lemma admissible_x : Admissible p x := by
  refine ⟨fun n => Measurable.of_discrete, ?_, ?_, ?_, ?_⟩
  · intro n i
    refine ⟨integrable_finite _ _, ?_⟩
    rw [integral_p]
    norm_num [x]
  · intro n i
    refine ⟨integrable_finite _ _, ?_⟩
    rw [integral_p]
    norm_num [x]
  · refine ⟨1 / (2 * (1 + (2 : ℝ) ^ 2)), by positivity, ?_⟩
    intro n i
    exact tail_of_bound v 2 (by norm_num) v_bound
  · intro n y
    let B : ℝ := 2 * |∑ i, y i|
    refine ⟨1 / (2 * (1 + B ^ 2)), by positivity, tail_of_bound _ B (by dsimp [B]; positivity) ?_⟩
    intro w
    simp only [x, ← Finset.mul_sum, abs_mul]
    exact mul_le_mul_of_nonneg_right (v_bound w) (abs_nonneg _)

lemma norm_x (n : ℕ) (w : Fin 3) :
    euclNorm (x n w) = Real.sqrt n * |v w| := by
  simp [euclNorm, x, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]

lemma integral_norm (n : ℕ) :
    (∫ w, euclNorm (x n w) ∂p) = Real.sqrt n / 2 := by
  rw [integral_p]
  simp only [norm_x]
  norm_num
  ring

lemma psi_lower (f : Fin 3 → ℝ) (a : ℝ) (ha : 1 ≤ a)
    (hf : ∀ w, f w ^ 2 = a ^ 2) : 1 ≤ psi2 p f := by
  have h_eval (t : ℝ) :
      (∫⁻ w, ENNReal.ofReal (Real.exp (f w ^ 2 / t ^ 2)) ∂p) =
        ENNReal.ofReal (Real.exp (a ^ 2 / t ^ 2)) := by
    simp [hf]
  unfold psi2
  apply le_csInf
  · refine ⟨2 * a, by linarith, ?_⟩
    rw [h_eval]
    have ha0 : a ≠ 0 := by linarith
    have heq : a ^ 2 / (2 * a) ^ 2 = (1 / 4 : ℝ) := by
      field_simp
      ring
    rw [heq]
    have he := Real.add_one_le_exp (-(1 / 4 : ℝ))
    rw [Real.exp_neg] at he
    rw [← one_div] at he
    have hh := (le_div_iff₀ (Real.exp_pos _)).mp he
    have : Real.exp (1 / 4 : ℝ) ≤ 2 := by linarith
    simpa using ENNReal.ofReal_le_ofReal this
  · intro t ht
    obtain ⟨ht, ht'⟩ := ht
    rw [h_eval] at ht'
    have h_exp : Real.exp (a ^ 2 / t ^ 2) ≤ 2 := by
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp (by simpa using ht')
    have hratio : a ^ 2 / t ^ 2 ≤ 1 := by
      linarith [Real.add_one_le_exp (a ^ 2 / t ^ 2)]
    have hs := (div_le_iff₀ (sq_pos_of_pos ht)).mp hratio
    by_contra! h
    nlinarith

lemma sqrt_ge_one {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ Real.sqrt n := by
  have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa using Real.sqrt_le_sqrt h

lemma sq_dev (n : ℕ) (w : Fin 3) :
    (euclNorm (x n w) - Real.sqrt n) ^ 2 = (Real.sqrt n) ^ 2 := by
  rcases abs_v w with h | h <;> rw [norm_x, h] <;> ring

lemma sq_dev_div (n : ℕ) (hn : 1 ≤ n) (w : Fin 3) :
    (euclNorm (x n w) / Real.sqrt n - 1) ^ 2 = (1 : ℝ) ^ 2 := by
  have hs : Real.sqrt n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (sqrt_ge_one hn))
  rw [norm_x, mul_comm, mul_div_cancel_right₀ _ hs]
  rcases abs_v w with h | h <;> rw [h] <;> norm_num

end Mo357484

open Mo357484

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357484.main) := by
  have hn : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  intro h
  rcases h with h | h | h | h
  · have ht := h (Fin 3) p x admissible_x
    have he := ht.eventually (Ioi_mem_nhds (show (-1 / 4 : ℝ) < 0 by norm_num))
    obtain ⟨n, he, hn⟩ := (he.and hn).exists
    change (-1 / 4 : ℝ) < (∫ w, euclNorm (x n w) ∂p) - Real.sqrt n at he
    rw [integral_norm] at he
    linarith [sqrt_ge_one hn]
  · have ht := h (Fin 3) p x admissible_x
    have he := ht.eventually (Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))
    obtain ⟨n, he, hn⟩ := (he.and hn).exists
    change (3 / 4 : ℝ) < (∫ w, euclNorm (x n w) ∂p) / Real.sqrt n at he
    rw [integral_norm] at he
    have hs : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one (sqrt_ge_one hn)
    have := (lt_div_iff₀ hs).mp he
    linarith
  · have ht := h (Fin 3) p x admissible_x
    have he := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨n, he, hn⟩ := (he.and hn).exists
    exact (not_lt_of_ge (psi_lower _ _ (sqrt_ge_one hn) (sq_dev n))) he
  · have ht := h (Fin 3) p x admissible_x
    have he := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨n, he, hn⟩ := (he.and hn).exists
    exact (not_lt_of_ge (psi_lower _ _ le_rfl (sq_dev_div n hn))) he
