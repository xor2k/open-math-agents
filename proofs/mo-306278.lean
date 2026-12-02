import OMAStatements.S_mo_306278

open scoped Topology
open Filter
open OMA.S_mo_306278

/- The integer translations below realize the bounded deck periods observed by
Alessio Pellegrini in the rank-two case.
https://mathoverflow.net/questions/306278/pullback-of-morse-form-satisfies-palais-smale -/

private theorem exists_coordinate_critical {c : ℝ} (hc : 0 ≤ c) (hle : c ≤ 2 * Real.pi) :
    ∃ t : ℝ, c + 2 * Real.pi * Real.cos (2 * Real.pi * t) = 0 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlo : -1 ≤ -c / (2 * Real.pi) := (le_div_iff₀ hπ).2 (by linarith)
  have hhi : -c / (2 * Real.pi) ≤ 1 := (div_le_iff₀ hπ).2 (by linarith)
  refine ⟨Real.arccos (-c / (2 * Real.pi)) / (2 * Real.pi), ?_⟩
  simp only [← mul_div_assoc, mul_div_cancel_left₀ _ hπ.ne', Real.cos_arccos hlo hhi,
    add_neg_cancel]

private theorem translate_int (a b : ℝ) (m n : ℤ) :
    gradF (a + (m : ℝ), b + (n : ℝ)) = gradF (a, b) ∧
      F (a + (m : ℝ), b + (n : ℝ)) = F (a, b) + ((m : ℝ) + Real.sqrt 2 * (n : ℝ)) := by
  have phase (t : ℝ) (k : ℤ) :
      2 * Real.pi * (t + (k : ℝ)) = 2 * Real.pi * t + (k : ℝ) * (2 * Real.pi) := by
    ring
  constructor
  · simp only [gradF, phase, Real.cos_add_int_mul_two_pi]
  · simp only [F, phase, Real.sin_add_int_mul_two_pi]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_306278.main := by
  intro hPS
  have hsqrt : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  obtain ⟨a, ha⟩ := exists_coordinate_critical (c := 1) (by norm_num)
    (by linarith [Real.pi_gt_three])
  obtain ⟨b, hb⟩ := exists_coordinate_critical (Real.sqrt_nonneg 2)
    (by linarith [Real.pi_gt_three])
  have hcritical : gradF (a, b) = 0 := Prod.ext ha hb
  let m (n : ℕ) : ℤ := -⌊Real.sqrt 2 * (n : ℝ)⌋
  let x (n : ℕ) : ℝ × ℝ := (a + (m n : ℝ), b + (n : ℝ))
  have htranslate (n : ℕ) : gradF (x n) = gradF (a, b) ∧
      F (x n) = F (a, b) + Int.fract (Real.sqrt 2 * (n : ℝ)) := by
    simpa only [x, m, Int.cast_neg, Int.cast_natCast, Int.fract, neg_add_eq_sub] using
      translate_int a b (m n) (n : ℤ)
  have hbound : ∃ C : ℝ, ∀ n : ℕ, |F (x n)| ≤ C := by
    refine ⟨|F (a, b)| + 1, fun n => ?_⟩
    rw [(htranslate n).2]
    calc
      _ ≤ |F (a, b)| + |Int.fract (Real.sqrt 2 * (n : ℝ))| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (Int.fract_nonneg (Real.sqrt 2 * (n : ℝ)))]
        linarith [Int.fract_lt_one (Real.sqrt 2 * (n : ℝ))]
  have hzero (n : ℕ) : gradF (x n) = 0 := (htranslate n).1.trans hcritical
  have hgrad : Tendsto (fun n => gradF (x n)) atTop (𝓝 0) := by
    simp only [hzero]
    exact tendsto_const_nhds
  obtain ⟨φ, hφ, y, hy⟩ := hPS x hbound hgrad
  have hdiv : Tendsto (fun n : ℕ => (x n).2) atTop atTop :=
    tendsto_atTop_add_const_left _ b tendsto_natCast_atTop_atTop
  have hconv : Tendsto (fun n : ℕ => (x (φ n)).2) atTop (𝓝 y.2) :=
    (continuous_snd.tendsto y).comp hy
  exact not_tendsto_atTop_of_tendsto_nhds hconv (hdiv.comp hφ.tendsto_atTop)
