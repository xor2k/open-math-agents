import OMAStatements.S_mo_499508

/-!
# Proof that the five-disk probability satisfies 0 < p < 1

We prove `0 < p ∧ p < 1` for the sequential conditional integral `p` of `fits5` over `C`:

1. For `p < 1`, we exhibit three radius-`1/50` balls inside `C` at mutual distance `> 2`
   whose centers cover `C` with balls of radius `< 2`. Whenever `c₁, c₂, c₃` lie in these balls,
   the feasible set for `c₄` is empty, bounding the conditional integral away from `1`.
2. We prove Borel measurability of `fits5` (as the projection of a closed subset of the
   compact product `(E⁴) × C`) and of the iterated conditional integrals (via Tonelli/Fubini
   measurability on finite-volume feasible slices).
3. For `0 < p`, we exhibit four radius-`1/20` balls inside `C` together with a fifth point
   `p₅ ∈ C`, all pairwise at distance `> 2`, giving a strictly positive lower bound for `p`.
-/

namespace MO499508

open OMA.S_mo_499508 MeasureTheory Set
open scoped Classical

section Geometry

noncomputable def pt (x y : ℝ) : E := WithLp.toLp 2 ![x, y]

lemma pt_apply_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]

lemma pt_apply_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

lemma norm_sq_eq (u : E) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma dist_sq_eq (u v : E) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp

lemma volume_C_pos : 0 < (volume : Measure E) C :=
  lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) (by norm_num : (0 : ℝ) < 2))
    (measure_mono Metric.ball_subset_closedBall)

lemma volume_C_lt_top : (volume : Measure E) C < ⊤ :=
  measure_closedBall_lt_top

lemma volume_C_ne_zero : (volume : Measure E) C ≠ 0 :=
  volume_C_pos.ne'

lemma volume_C_ne_top : (volume : Measure E) C ≠ ⊤ :=
  volume_C_lt_top.ne

lemma feasible_subset_C (prev : List E) : feasible prev ⊆ C :=
  Set.sdiff_subset

lemma volume_feasible_ne_top (prev : List E) : (volume : Measure E) (feasible prev) ≠ ⊤ :=
  ne_top_of_le_ne_top volume_C_ne_top (measure_mono (feasible_subset_C prev))

lemma mem_feasible_iff (prev : List E) (y : E) :
    y ∈ feasible prev ↔ y ∈ C ∧ ∀ c ∈ prev, (2 : ℝ) ≤ dist y c := by
  simp only [feasible, Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and,
    Metric.mem_ball, not_lt]

end Geometry

section CondIntegrals

lemma integral_cond_bounds {S : Set E} (hS : (volume : Measure E) S ≠ ⊤) {f : E → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    0 ≤ ∫ x, f x ∂(ProbabilityTheory.cond volume S) ∧
      ∫ x, f x ∂(ProbabilityTheory.cond volume S) ≤ 1 := by
  refine ⟨integral_nonneg hf0, ?_⟩
  by_cases h0 : (volume : Measure E) S = 0
  · have hμ : ProbabilityTheory.cond (volume : Measure E) S = 0 := by
      unfold ProbabilityTheory.cond
      rw [Measure.restrict_eq_zero.mpr h0, smul_zero]
    rw [hμ, integral_zero_measure]
    norm_num
  · have : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure E) S) :=
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 hS
    by_cases hint : Integrable f (ProbabilityTheory.cond (volume : Measure E) S)
    · calc
        ∫ x, f x ∂(ProbabilityTheory.cond volume S)
          ≤ ∫ _x, (1 : ℝ) ∂(ProbabilityTheory.cond volume S) :=
            integral_mono hint (integrable_const 1) hf1
        _ = 1 := by simp
    · rw [integral_undef hint]
      norm_num

lemma cond_measure_ge_div_C {S B : Set E} (hBS : B ⊆ S) (hSC : S ⊆ C)
    (hBm : MeasurableSet B) (hBpos : 0 < (volume : Measure E) B) :
    0 < (volume B / volume C).toReal ∧
      (volume B / volume C).toReal ≤ 1 ∧
      (volume B / volume C).toReal ≤ (ProbabilityTheory.cond (volume : Measure E) S B).toReal := by
  have hB_le_S : (volume : Measure E) B ≤ volume S := measure_mono hBS
  have hS_le_C : (volume : Measure E) S ≤ volume C := measure_mono hSC
  have hB_le_C : (volume : Measure E) B ≤ volume C := hB_le_S.trans hS_le_C
  have hS_pos : 0 < (volume : Measure E) S := hBpos.trans_le hB_le_S
  have hS_ne_zero : (volume : Measure E) S ≠ 0 := hS_pos.ne'
  have hS_ne_top : (volume : Measure E) S ≠ ⊤ := ne_top_of_le_ne_top volume_C_ne_top hS_le_C
  have hB_ne_top : (volume : Measure E) B ≠ ⊤ := ne_top_of_le_ne_top volume_C_ne_top hB_le_C
  have hdiv_pos : 0 < volume B / volume C :=
    ENNReal.div_pos hBpos.ne' volume_C_ne_top
  have hdiv_ne_top : volume B / volume C ≠ ⊤ :=
    ENNReal.div_ne_top hB_ne_top volume_C_ne_zero
  have hdiv_le_one : volume B / volume C ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using hB_le_C)
  have hcond_eq : ProbabilityTheory.cond (volume : Measure E) S B = volume B / volume S := by
    rw [ProbabilityTheory.cond_apply' hBm, Set.inter_eq_right.mpr hBS, div_eq_mul_inv, mul_comm]
  have hdiv_le_cond : volume B / volume C ≤ ProbabilityTheory.cond (volume : Measure E) S B := by
    rw [hcond_eq, div_eq_mul_inv, div_eq_mul_inv]
    gcongr
  have hcond_ne_top : ProbabilityTheory.cond (volume : Measure E) S B ≠ ⊤ := by
    rw [hcond_eq]
    exact ENNReal.div_ne_top hB_ne_top hS_ne_zero
  refine ⟨ENNReal.toReal_pos hdiv_pos.ne' hdiv_ne_top, ?_, ?_⟩
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top hdiv_le_one
  · exact ENNReal.toReal_mono hcond_ne_top hdiv_le_cond

lemma integral_cond_le_one_sub_mul {S B : Set E} (hBS : B ⊆ S) (hSC : S ⊆ C)
    (hBm : MeasurableSet B) (hBpos : 0 < (volume : Measure E) B)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : E → ℝ} (_hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfB : ∀ x ∈ B, f x ≤ 1 - α) :
    ∫ x, f x ∂(ProbabilityTheory.cond volume S) ≤ 1 - α * (volume B / volume C).toReal := by
  obtain ⟨hγ_pos, hγ_le, hγ_cond⟩ := cond_measure_ge_div_C hBS hSC hBm hBpos
  have hS_pos : 0 < (volume : Measure E) S := hBpos.trans_le (measure_mono hBS)
  have hS_ne_top : (volume : Measure E) S ≠ ⊤ :=
    ne_top_of_le_ne_top volume_C_ne_top (measure_mono hSC)
  have : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure E) S) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos.ne' hS_ne_top
  set μ := ProbabilityTheory.cond (volume : Measure E) S
  have hrhs_nn : 0 ≤ 1 - α * (volume B / volume C).toReal := by nlinarith
  by_cases hint : Integrable f μ
  · set h : E → ℝ := fun x => (1 : ℝ) - B.indicator (fun _ => α) x
    have hh_int : Integrable h μ :=
      (integrable_const (1 : ℝ)).sub ((integrable_const α).indicator hBm)
    have hf_le_h : ∀ x, f x ≤ h x := by
      intro x
      by_cases hx : x ∈ B
      · simpa [h, hx] using hfB x hx
      · simpa [h, hx] using hf1 x
    have hint_le : ∫ x, f x ∂μ ≤ ∫ x, h x ∂μ := integral_mono hint hh_int hf_le_h
    have hh_eq : ∫ x, h x ∂μ = 1 - α * (μ B).toReal := by
      simp only [h]
      rw [integral_sub (integrable_const 1) ((integrable_const α).indicator hBm),
        integral_const, integral_indicator hBm, integral_const,
        Measure.real_def, Measure.real_def, measure_univ, ENNReal.toReal_one,
        Measure.restrict_apply_univ, smul_eq_mul, smul_eq_mul, one_mul, mul_comm (μ B).toReal α]
    have hmul : α * (volume B / volume C).toReal ≤ α * (μ B).toReal :=
      mul_le_mul_of_nonneg_left hγ_cond hα0
    linarith
  · rw [integral_undef hint]
    exact hrhs_nn

lemma integral_cond_ge_mul {S B : Set E} (hBS : B ⊆ S) (hSC : S ⊆ C)
    (hBm : MeasurableSet B) (hBpos : 0 < (volume : Measure E) B)
    {α : ℝ} (hα0 : 0 ≤ α)
    {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfB : ∀ x ∈ B, α ≤ f x) :
    α * (volume B / volume C).toReal ≤ ∫ x, f x ∂(ProbabilityTheory.cond volume S) := by
  obtain ⟨_, _, hγ_cond⟩ := cond_measure_ge_div_C hBS hSC hBm hBpos
  have hS_pos : 0 < (volume : Measure E) S := hBpos.trans_le (measure_mono hBS)
  have hS_ne_top : (volume : Measure E) S ≠ ⊤ :=
    ne_top_of_le_ne_top volume_C_ne_top (measure_mono hSC)
  have : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure E) S) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos.ne' hS_ne_top
  set μ := ProbabilityTheory.cond (volume : Measure E) S
  have hf_int : Integrable f μ :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hf0 x)]
      exact hf1 x)
  have hg_int : Integrable (B.indicator (fun _ => α)) μ :=
    (integrable_const α).indicator hBm
  have hg_le_f : ∀ x, B.indicator (fun _ => α) x ≤ f x := by
    intro x
    by_cases hx : x ∈ B
    · simpa [hx] using hfB x hx
    · simpa [hx] using hf0 x
  have hint_le : ∫ x, B.indicator (fun _ => α) x ∂μ ≤ ∫ x, f x ∂μ :=
    integral_mono hg_int hf_int hg_le_f
  have hg_eq : ∫ x, B.indicator (fun _ => α) x ∂μ = α * (μ B).toReal := by
    rw [integral_indicator hBm, integral_const, Measure.real_def,
      Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  have hmul : α * (volume B / volume C).toReal ≤ α * (μ B).toReal :=
    mul_le_mul_of_nonneg_left hγ_cond hα0
  linarith

end CondIntegrals

section Integrands

noncomputable def g₄ (c₁ c₂ c₃ c₄ : E) : ℝ :=
  if fits5 ![c₁, c₂, c₃, c₄] then 1 else 0

noncomputable def g₃ (c₁ c₂ c₃ : E) : ℝ :=
  ∫ c₄, g₄ c₁ c₂ c₃ c₄ ∂(ProbabilityTheory.cond volume (feasible [c₁, c₂, c₃]))

noncomputable def g₂ (c₁ c₂ : E) : ℝ :=
  ∫ c₃, g₃ c₁ c₂ c₃ ∂(ProbabilityTheory.cond volume (feasible [c₁, c₂]))

noncomputable def g₁ (c₁ : E) : ℝ :=
  ∫ c₂, g₂ c₁ c₂ ∂(ProbabilityTheory.cond volume (feasible [c₁]))

lemma p_eq_integral_g₁ : p = ∫ c₁, g₁ c₁ ∂(ProbabilityTheory.cond volume C) :=
  rfl

lemma g₄_bounds (c₁ c₂ c₃ c₄ : E) : 0 ≤ g₄ c₁ c₂ c₃ c₄ ∧ g₄ c₁ c₂ c₃ c₄ ≤ 1 := by
  unfold g₄
  split_ifs <;> norm_num

lemma g₃_bounds (c₁ c₂ c₃ : E) : 0 ≤ g₃ c₁ c₂ c₃ ∧ g₃ c₁ c₂ c₃ ≤ 1 :=
  integral_cond_bounds (volume_feasible_ne_top _)
    (fun c₄ => (g₄_bounds c₁ c₂ c₃ c₄).1) (fun c₄ => (g₄_bounds c₁ c₂ c₃ c₄).2)

lemma g₂_bounds (c₁ c₂ : E) : 0 ≤ g₂ c₁ c₂ ∧ g₂ c₁ c₂ ≤ 1 :=
  integral_cond_bounds (volume_feasible_ne_top _)
    (fun c₃ => (g₃_bounds c₁ c₂ c₃).1) (fun c₃ => (g₃_bounds c₁ c₂ c₃).2)

lemma g₁_bounds (c₁ : E) : 0 ≤ g₁ c₁ ∧ g₁ c₁ ≤ 1 :=
  integral_cond_bounds (volume_feasible_ne_top _)
    (fun c₂ => (g₂_bounds c₁ c₂).1) (fun c₂ => (g₂_bounds c₁ c₂).2)

end Integrands

section UpperBound

noncomputable def q₁ : E := pt (6 / 5) 0
noncomputable def q₂ : E := pt (-3 / 5) (26 / 25)
noncomputable def q₃ : E := pt (-3 / 5) (-26 / 25)

noncomputable def B₁ : Set E := Metric.ball q₁ (1 / 50)
noncomputable def B₂ : Set E := Metric.ball q₂ (1 / 50)
noncomputable def B₃ : Set E := Metric.ball q₃ (1 / 50)

lemma q₁_norm_le : ‖q₁‖ ≤ 13 / 10 := by
  have hsq : ‖q₁‖ ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := by
    rw [norm_sq_eq]
    simp [q₁, pt_apply_zero, pt_apply_one]
    norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

lemma q₂_norm_le : ‖q₂‖ ≤ 13 / 10 := by
  have hsq : ‖q₂‖ ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := by
    rw [norm_sq_eq]
    simp [q₂, pt_apply_zero, pt_apply_one]
    norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

lemma q₃_norm_le : ‖q₃‖ ≤ 13 / 10 := by
  have hsq : ‖q₃‖ ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := by
    rw [norm_sq_eq]
    simp [q₃, pt_apply_zero, pt_apply_one]
    norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

lemma ball_subset_C_of_norm_le {q : E} (hq : ‖q‖ ≤ 13 / 10) :
    Metric.ball q (1 / 50) ⊆ C := by
  intro x hx
  rw [Metric.mem_ball, dist_comm] at hx
  change x ∈ Metric.closedBall (0 : E) 2
  rw [Metric.mem_closedBall, dist_zero_right]
  have htri : ‖x‖ ≤ ‖q‖ + ‖x - q‖ := by
    simpa using norm_add_le q (x - q)
  rw [← dist_eq_norm, dist_comm] at htri
  linarith [hx]

lemma B₁_subset_C : B₁ ⊆ C := ball_subset_C_of_norm_le q₁_norm_le
lemma B₂_subset_C : B₂ ⊆ C := ball_subset_C_of_norm_le q₂_norm_le
lemma B₃_subset_C : B₃ ⊆ C := ball_subset_C_of_norm_le q₃_norm_le

lemma dist_q₁_q₂ : 51 / 25 < dist q₁ q₂ := by
  have hsq : (51 / 25 : ℝ) ^ 2 < dist q₁ q₂ ^ 2 := by
    rw [dist_sq_eq]
    simp [q₁, q₂, pt_apply_zero, pt_apply_one]
    norm_num
  nlinarith [dist_nonneg (x := q₁) (y := q₂)]

lemma dist_q₁_q₃ : 51 / 25 < dist q₁ q₃ := by
  have hsq : (51 / 25 : ℝ) ^ 2 < dist q₁ q₃ ^ 2 := by
    rw [dist_sq_eq]
    simp [q₁, q₃, pt_apply_zero, pt_apply_one]
    norm_num
  nlinarith [dist_nonneg (x := q₁) (y := q₃)]

lemma dist_q₂_q₃ : 51 / 25 < dist q₂ q₃ := by
  have hsq : (51 / 25 : ℝ) ^ 2 < dist q₂ q₃ ^ 2 := by
    rw [dist_sq_eq]
    simp [q₂, q₃, pt_apply_zero, pt_apply_one]
    norm_num
  nlinarith [dist_nonneg (x := q₂) (y := q₃)]

lemma dist_gt_two_of_balls {u v u₀ v₀ : E} (hu : u ∈ Metric.ball u₀ (1 / 50))
    (hv : v ∈ Metric.ball v₀ (1 / 50)) (huv : 51 / 25 < dist u₀ v₀) :
    (2 : ℝ) ≤ dist u v := by
  rw [Metric.mem_ball] at hu hv
  have htri : dist u₀ v₀ ≤ dist u₀ u + dist u v + dist v v₀ := by
    linarith [dist_triangle u₀ u v₀, dist_triangle u v v₀]
  rw [dist_comm u₀ u] at htri
  linarith

lemma covering_C_by_three {x : E} (hx : x ∈ C) :
    dist x q₁ < 19 / 10 ∨ dist x q₂ < 19 / 10 ∨ dist x q₃ < 19 / 10 := by
  change x ∈ Metric.closedBall (0 : E) 2 at hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hnorm : (x 0) ^ 2 + (x 1) ^ 2 ≤ 4 := by
    rw [← norm_sq_eq]
    nlinarith [norm_nonneg x]
  have hx0_lo : -2 ≤ x 0 := by nlinarith
  have hx0_hi : x 0 ≤ 2 := by nlinarith
  have hx1_lo : -2 ≤ x 1 := by nlinarith
  have hx1_hi : x 1 ≤ 2 := by nlinarith
  by_cases h0 : 4 / 5 ≤ x 0
  · left
    have hsq : dist x q₁ ^ 2 < (19 / 10 : ℝ) ^ 2 := by
      rw [dist_sq_eq, q₁, pt_apply_zero, pt_apply_one]
      nlinarith
    nlinarith [dist_nonneg (x := x) (y := q₁)]
  · push Not at h0
    by_cases h1 : 0 ≤ x 1
    · right; left
      have hsq : dist x q₂ ^ 2 < (19 / 10 : ℝ) ^ 2 := by
        rw [dist_sq_eq, q₂, pt_apply_zero, pt_apply_one]
        nlinarith
      nlinarith [dist_nonneg (x := x) (y := q₂)]
    · right; right
      have hsq : dist x q₃ ^ 2 < (19 / 10 : ℝ) ^ 2 := by
        rw [dist_sq_eq, q₃, pt_apply_zero, pt_apply_one]
        nlinarith
      nlinarith [dist_nonneg (x := x) (y := q₃)]

lemma feasible_three_empty {c₁ c₂ c₃ : E} (hc₁ : c₁ ∈ B₁) (hc₂ : c₂ ∈ B₂) (hc₃ : c₃ ∈ B₃) :
    feasible [c₁, c₂, c₃] = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_feasible_iff] at hx
  rcases hx with ⟨hxC, hdist⟩
  simp only [B₁, B₂, B₃, Metric.mem_ball] at hc₁ hc₂ hc₃
  rcases covering_C_by_three hxC with h1 | h2 | h3
  · have hlt : dist x c₁ < 2 := by
      linarith [dist_triangle x q₁ c₁, dist_comm c₁ q₁]
    have hge := hdist c₁ (by simp)
    linarith [dist_comm x c₁]
  · have hlt : dist x c₂ < 2 := by
      linarith [dist_triangle x q₂ c₂, dist_comm c₂ q₂]
    have hge := hdist c₂ (by simp)
    linarith [dist_comm x c₂]
  · have hlt : dist x c₃ < 2 := by
      linarith [dist_triangle x q₃ c₃, dist_comm c₃ q₃]
    have hge := hdist c₃ (by simp)
    linarith [dist_comm x c₃]

lemma p_lt_one : p < 1 := by
  set δ₁ : ℝ := ((volume : Measure E) B₁ / volume C).toReal
  set δ₂ : ℝ := ((volume : Measure E) B₂ / volume C).toReal
  set δ₃ : ℝ := ((volume : Measure E) B₃ / volume C).toReal
  have hB₁_pos : 0 < (volume : Measure E) B₁ := Metric.measure_ball_pos volume q₁ (by norm_num)
  have hB₂_pos : 0 < (volume : Measure E) B₂ := Metric.measure_ball_pos volume q₂ (by norm_num)
  have hB₃_pos : 0 < (volume : Measure E) B₃ := Metric.measure_ball_pos volume q₃ (by norm_num)
  have hδ₁_bounds := cond_measure_ge_div_C B₁_subset_C Subset.rfl measurableSet_ball hB₁_pos
  have hδ₂_bounds := cond_measure_ge_div_C B₂_subset_C Subset.rfl measurableSet_ball hB₂_pos
  have hδ₃_bounds := cond_measure_ge_div_C B₃_subset_C Subset.rfl measurableSet_ball hB₃_pos
  have hδ₁_pos : 0 < δ₁ := hδ₁_bounds.1
  have hδ₂_pos : 0 < δ₂ := hδ₂_bounds.1
  have hδ₃_pos : 0 < δ₃ := hδ₃_bounds.1
  have hδ₂_le : δ₂ ≤ 1 := hδ₂_bounds.2.1
  have hδ₃_le : δ₃ ≤ 1 := hδ₃_bounds.2.1
  have hg₃_zero : ∀ c₁ ∈ B₁, ∀ c₂ ∈ B₂, ∀ c₃ ∈ B₃, g₃ c₁ c₂ c₃ = 0 := by
    intro c₁ hc₁ c₂ hc₂ c₃ hc₃
    unfold g₃
    have hemp : feasible [c₁, c₂, c₃] = ∅ := feasible_three_empty hc₁ hc₂ hc₃
    have hμ : ProbabilityTheory.cond (volume : Measure E) (feasible [c₁, c₂, c₃]) = 0 := by
      unfold ProbabilityTheory.cond
      rw [hemp, Measure.restrict_empty, smul_zero]
    rw [hμ, integral_zero_measure]
  have hg₂_ub : ∀ c₁ ∈ B₁, ∀ c₂ ∈ B₂, g₂ c₁ c₂ ≤ 1 - δ₃ := by
    intro c₁ hc₁ c₂ hc₂
    have hB₃_sub : B₃ ⊆ feasible [c₁, c₂] := by
      intro c₃ hc₃
      rw [mem_feasible_iff]
      refine ⟨B₃_subset_C hc₃, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact dist_gt_two_of_balls hc₃ hc₁ (by rw [dist_comm]; exact dist_q₁_q₃)
      · exact dist_gt_two_of_balls hc₃ hc₂ (by rw [dist_comm]; exact dist_q₂_q₃)
    have h := integral_cond_le_one_sub_mul hB₃_sub (feasible_subset_C _) measurableSet_ball hB₃_pos
      zero_le_one le_rfl (fun c₃ => (g₃_bounds c₁ c₂ c₃).1) (fun c₃ => (g₃_bounds c₁ c₂ c₃).2)
      (fun c₃ hc₃ => by rw [hg₃_zero c₁ hc₁ c₂ hc₂ c₃ hc₃]; norm_num)
    simpa [g₂, δ₃] using h
  have hg₁_ub : ∀ c₁ ∈ B₁, g₁ c₁ ≤ 1 - δ₃ * δ₂ := by
    intro c₁ hc₁
    have hB₂_sub : B₂ ⊆ feasible [c₁] := by
      intro c₂ hc₂
      rw [mem_feasible_iff]
      refine ⟨B₂_subset_C hc₂, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact dist_gt_two_of_balls hc₂ hc₁ (by rw [dist_comm]; exact dist_q₁_q₂)
    exact integral_cond_le_one_sub_mul hB₂_sub (feasible_subset_C _) measurableSet_ball hB₂_pos
      hδ₃_pos.le hδ₃_le (fun c₂ => (g₂_bounds c₁ c₂).1) (fun c₂ => (g₂_bounds c₁ c₂).2)
      (fun c₂ hc₂ => hg₂_ub c₁ hc₁ c₂ hc₂)
  have hp_ub : p ≤ 1 - (δ₃ * δ₂) * δ₁ := by
    rw [p_eq_integral_g₁]
    exact integral_cond_le_one_sub_mul B₁_subset_C Subset.rfl measurableSet_ball hB₁_pos
      (mul_nonneg hδ₃_pos.le hδ₂_pos.le) (mul_le_one₀ hδ₃_le hδ₂_pos.le hδ₂_le)
      (fun c₁ => (g₁_bounds c₁).1) (fun c₁ => (g₁_bounds c₁).2) hg₁_ub
  have hprod_pos : 0 < (δ₃ * δ₂) * δ₁ := mul_pos (mul_pos hδ₃_pos hδ₂_pos) hδ₁_pos
  linarith

end UpperBound

section Measurability

lemma isClosed_fits5 :
    IsClosed { q : E × E × E × E | fits5 ![q.1, q.2.1, q.2.2.1, q.2.2.2] } := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) 2)
  let K : Set ((E × E × E × E) × C) :=
    { p | (2 : ℝ) ≤ dist p.1.1 p.2.1 ∧ (2 : ℝ) ≤ dist p.1.2.1 p.2.1 ∧
          (2 : ℝ) ≤ dist p.1.2.2.1 p.2.1 ∧ (2 : ℝ) ≤ dist p.1.2.2.2 p.2.1 }
  have hK_closed : IsClosed K := by
    refine IsClosed.inter (isClosed_le continuous_const
      (continuous_fst.fst.dist (continuous_subtype_val.comp continuous_snd))) ?_
    refine IsClosed.inter (isClosed_le continuous_const
      ((continuous_fst.snd.fst).dist (continuous_subtype_val.comp continuous_snd))) ?_
    refine IsClosed.inter (isClosed_le continuous_const
      ((continuous_fst.snd.snd.fst).dist (continuous_subtype_val.comp continuous_snd))) ?_
    exact isClosed_le continuous_const
      ((continuous_fst.snd.snd.snd).dist (continuous_subtype_val.comp continuous_snd))
  have hproj : Prod.fst '' K = { q : E × E × E × E | fits5 ![q.1, q.2.1, q.2.2.1, q.2.2.2] } := by
    ext q
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h0, h1, h2, h3⟩, rfl⟩
      refine ⟨b.1, b.2, fun i => ?_⟩
      fin_cases i <;> assumption
    · rintro ⟨b, hb, hdist⟩
      exact ⟨(q, ⟨b, hb⟩), ⟨hdist 0, hdist 1, hdist 2, hdist 3⟩, rfl⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace K hK_closed

lemma measurable_g₄_prod :
    Measurable (fun q : E × E × E × E => g₄ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hset : MeasurableSet { q : E × E × E × E | fits5 ![q.1, q.2.1, q.2.2.1, q.2.2.2] } :=
    isClosed_fits5.measurableSet
  exact Measurable.ite hset measurable_const measurable_const

lemma measurable_integral_cond {X : Type*} [MeasurableSpace X]
    (S : X → Set E)
    (hS : MeasurableSet { p : X × E | p.2 ∈ S p.1 })
    (F : X × E → ℝ) (hF : Measurable F) :
    Measurable (fun x : X => ∫ y, F (x, y) ∂(ProbabilityTheory.cond volume (S x))) := by
  let A : Set (X × E) := { p : X × E | p.2 ∈ S p.1 }
  have hA : MeasurableSet A := hS
  have heq : ∀ x : X,
      ∫ y, F (x, y) ∂(ProbabilityTheory.cond volume (S x)) =
        ((volume : Measure E) (S x))⁻¹.toReal * ∫ y, A.indicator F (x, y) ∂volume := by
    intro x
    by_cases h0 : (volume : Measure E) (S x) = 0
    · have hμ : ProbabilityTheory.cond (volume : Measure E) (S x) = 0 := by
        unfold ProbabilityTheory.cond
        rw [Measure.restrict_eq_zero.mpr h0, smul_zero]
      rw [hμ, integral_zero_measure, h0, ENNReal.inv_zero, ENNReal.toReal_top, zero_mul]
    · have hSx_m : MeasurableSet (S x) := hA.preimage (measurable_const.prodMk measurable_id)
      have hind_eq : (fun y => (S x).indicator (fun y => F (x, y)) y) =
          (fun y => A.indicator F (x, y)) := by
        ext y
        simp only [Set.indicator_apply, A, mem_ofPred_eq]
      unfold ProbabilityTheory.cond
      rw [integral_smul_measure, smul_eq_mul, ← integral_indicator hSx_m, hind_eq]
  have hvol_meas : Measurable (fun x : X => (volume : Measure E) (S x)) := by
    have hvol_eq : ∀ x : X, (volume : Measure E) (S x) = ∫⁻ y, A.indicator 1 (x, y) ∂volume := by
      intro x
      have hSx_m : MeasurableSet (S x) := hA.preimage (measurable_const.prodMk measurable_id)
      have hind_eq : (fun y => (S x).indicator (1 : E → ENNReal) y) =
          (fun y => A.indicator (1 : X × E → ENNReal) (x, y)) := by
        ext y
        simp only [Set.indicator_apply, Pi.one_apply, A, mem_ofPred_eq]
      rw [← hind_eq, lintegral_indicator hSx_m]
      simp
    simp_rw [hvol_eq]
    exact (measurable_const.indicator hA).lintegral_prod_right'
  have hcoeff_meas : Measurable (fun x : X => ((volume : Measure E) (S x))⁻¹.toReal) :=
    hvol_meas.inv.ennreal_toReal
  have hint_meas : Measurable (fun x : X => ∫ y, A.indicator F (x, y) ∂volume) :=
    (hF.indicator hA).stronglyMeasurable.integral_prod_right'.measurable
  simp_rw [heq]
  exact hcoeff_meas.mul hint_meas

lemma measurable_g₃_prod :
    Measurable (fun q : E × E × E => g₃ q.1 q.2.1 q.2.2) := by
  have hC : IsClosed C := Metric.isClosed_closedBall
  have hS_closed : IsClosed { p : (E × E × E) × E | p.2 ∈ feasible [p.1.1, p.1.2.1, p.1.2.2] } := by
    have heq : { p : (E × E × E) × E | p.2 ∈ feasible [p.1.1, p.1.2.1, p.1.2.2] } =
        { p : (E × E × E) × E | p.2 ∈ C ∧ (2 : ℝ) ≤ dist p.2 p.1.1 ∧
          (2 : ℝ) ≤ dist p.2 p.1.2.1 ∧ (2 : ℝ) ≤ dist p.2 p.1.2.2 } := by
      ext p
      simp only [mem_ofPred_eq, mem_feasible_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
    rw [heq]
    refine IsClosed.inter (hC.preimage continuous_snd) ?_
    refine IsClosed.inter (isClosed_le continuous_const (continuous_snd.dist continuous_fst.fst)) ?_
    refine IsClosed.inter (isClosed_le continuous_const
      (continuous_snd.dist continuous_fst.snd.fst)) ?_
    exact isClosed_le continuous_const (continuous_snd.dist continuous_fst.snd.snd)
  let F : (E × E × E) × E → ℝ := fun p => g₄ p.1.1 p.1.2.1 p.1.2.2 p.2
  have hF : Measurable F := by
    have heq : F = (fun q : E × E × E × E => g₄ q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
        (fun p : (E × E × E) × E => (p.1.1, p.1.2.1, p.1.2.2, p.2)) := rfl
    rw [heq]
    exact measurable_g₄_prod.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
  exact measurable_integral_cond (fun q : E × E × E => feasible [q.1, q.2.1, q.2.2])
    hS_closed.measurableSet F hF

lemma measurable_g₂_prod :
    Measurable (fun q : E × E => g₂ q.1 q.2) := by
  have hC : IsClosed C := Metric.isClosed_closedBall
  have hS_closed : IsClosed { p : (E × E) × E | p.2 ∈ feasible [p.1.1, p.1.2] } := by
    have heq : { p : (E × E) × E | p.2 ∈ feasible [p.1.1, p.1.2] } =
        { p : (E × E) × E | p.2 ∈ C ∧ (2 : ℝ) ≤ dist p.2 p.1.1 ∧ (2 : ℝ) ≤ dist p.2 p.1.2 } := by
      ext p
      simp only [mem_ofPred_eq, mem_feasible_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
    rw [heq]
    refine IsClosed.inter (hC.preimage continuous_snd) ?_
    refine IsClosed.inter (isClosed_le continuous_const (continuous_snd.dist continuous_fst.fst)) ?_
    exact isClosed_le continuous_const (continuous_snd.dist continuous_fst.snd)
  let F : (E × E) × E → ℝ := fun p => g₃ p.1.1 p.1.2 p.2
  have hF : Measurable F := by
    have heq : F = (fun q : E × E × E => g₃ q.1 q.2.1 q.2.2) ∘
        (fun p : (E × E) × E => (p.1.1, p.1.2, p.2)) := rfl
    rw [heq]
    exact measurable_g₃_prod.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  exact measurable_integral_cond (fun q : E × E => feasible [q.1, q.2])
    hS_closed.measurableSet F hF

lemma measurable_g₁ : Measurable g₁ := by
  have hC : IsClosed C := Metric.isClosed_closedBall
  have hS_closed : IsClosed { p : E × E | p.2 ∈ feasible [p.1] } := by
    have heq : { p : E × E | p.2 ∈ feasible [p.1] } =
        { p : E × E | p.2 ∈ C ∧ (2 : ℝ) ≤ dist p.2 p.1 } := by
      ext p
      simp only [mem_ofPred_eq, mem_feasible_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq]
    rw [heq]
    exact (hC.preimage continuous_snd).inter
      (isClosed_le continuous_const (continuous_snd.dist continuous_fst))
  exact measurable_integral_cond (fun c₁ : E => feasible [c₁])
    hS_closed.measurableSet (fun p : E × E => g₂ p.1 p.2) measurable_g₂_prod

lemma measurable_g₄_slice (c₁ c₂ c₃ : E) : Measurable (fun c₄ => g₄ c₁ c₂ c₃ c₄) :=
  measurable_g₄_prod.comp (f := fun c₄ : E => (c₁, c₂, c₃, c₄)) (by fun_prop)

lemma measurable_g₃_slice (c₁ c₂ : E) : Measurable (fun c₃ => g₃ c₁ c₂ c₃) :=
  measurable_g₃_prod.comp (f := fun c₃ : E => (c₁, c₂, c₃)) (by fun_prop)

lemma measurable_g₂_slice (c₁ : E) : Measurable (fun c₂ => g₂ c₁ c₂) :=
  measurable_g₂_prod.comp (f := fun c₂ : E => (c₁, c₂)) (by fun_prop)

end Measurability

section LowerBound

noncomputable def p₁ : E := pt (19 / 10) 0
noncomputable def p₂ : E := pt (6 / 10) (18 / 10)
noncomputable def p₃ : E := pt (-15 / 10) (11 / 10)
noncomputable def p₄ : E := pt (-15 / 10) (-11 / 10)
noncomputable def p₅ : E := pt (6 / 10) (-18 / 10)

noncomputable def A₁ : Set E := Metric.ball p₁ (1 / 20)
noncomputable def A₂ : Set E := Metric.ball p₂ (1 / 20)
noncomputable def A₃ : Set E := Metric.ball p₃ (1 / 20)
noncomputable def A₄ : Set E := Metric.ball p₄ (1 / 20)

lemma norm_le_19_10 {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ (19 / 10 : ℝ) ^ 2) :
    ‖pt x y‖ ≤ 19 / 10 := by
  have hsq : ‖pt x y‖ ^ 2 ≤ (19 / 10 : ℝ) ^ 2 := by
    rw [norm_sq_eq, pt_apply_zero, pt_apply_one]
    exact h
  exact le_of_sq_le_sq hsq (by norm_num)

lemma ball_1_20_subset_C {q : E} (hq : ‖q‖ ≤ 19 / 10) :
    Metric.ball q (1 / 20) ⊆ C := by
  intro x hx
  rw [Metric.mem_ball, dist_comm] at hx
  change x ∈ Metric.closedBall (0 : E) 2
  rw [Metric.mem_closedBall, dist_zero_right]
  have htri : ‖x‖ ≤ ‖q‖ + ‖x - q‖ := by
    simpa using norm_add_le q (x - q)
  rw [← dist_eq_norm, dist_comm] at htri
  linarith [hx]

lemma p₅_mem_C : p₅ ∈ C := by
  change p₅ ∈ Metric.closedBall (0 : E) 2
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : ‖p₅‖ ≤ 19 / 10 :=
    norm_le_19_10 (x := 6 / 10) (y := -18 / 10) (by norm_num)
  linarith

lemma A₁_subset_C : A₁ ⊆ C :=
  ball_1_20_subset_C (norm_le_19_10 (x := 19 / 10) (y := 0) (by norm_num))

lemma A₂_subset_C : A₂ ⊆ C :=
  ball_1_20_subset_C (norm_le_19_10 (x := 6 / 10) (y := 18 / 10) (by norm_num))

lemma A₃_subset_C : A₃ ⊆ C :=
  ball_1_20_subset_C (norm_le_19_10 (x := -15 / 10) (y := 11 / 10) (by norm_num))

lemma A₄_subset_C : A₄ ⊆ C :=
  ball_1_20_subset_C (norm_le_19_10 (x := -15 / 10) (y := -11 / 10) (by norm_num))

lemma dist_ge_22_10 {x₁ y₁ x₂ y₂ : ℝ} (h : (22 / 10 : ℝ) ^ 2 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    22 / 10 ≤ dist (pt x₁ y₁) (pt x₂ y₂) := by
  have hsq : (22 / 10 : ℝ) ^ 2 ≤ dist (pt x₁ y₁) (pt x₂ y₂) ^ 2 := by
    rw [dist_sq_eq, pt_apply_zero, pt_apply_zero, pt_apply_one, pt_apply_one]
    exact h
  nlinarith [dist_nonneg (x := pt x₁ y₁) (y := pt x₂ y₂)]

lemma dist_p₁_p₂ : 22 / 10 ≤ dist p₁ p₂ := dist_ge_22_10 (by norm_num)
lemma dist_p₁_p₃ : 22 / 10 ≤ dist p₁ p₃ := dist_ge_22_10 (by norm_num)
lemma dist_p₁_p₄ : 22 / 10 ≤ dist p₁ p₄ := dist_ge_22_10 (by norm_num)
lemma dist_p₁_p₅ : 22 / 10 ≤ dist p₁ p₅ := dist_ge_22_10 (by norm_num)
lemma dist_p₂_p₃ : 22 / 10 ≤ dist p₂ p₃ := dist_ge_22_10 (by norm_num)
lemma dist_p₂_p₄ : 22 / 10 ≤ dist p₂ p₄ := dist_ge_22_10 (by norm_num)
lemma dist_p₂_p₅ : 22 / 10 ≤ dist p₂ p₅ := dist_ge_22_10 (by norm_num)
lemma dist_p₃_p₄ : 22 / 10 ≤ dist p₃ p₄ := dist_ge_22_10 (by norm_num)
lemma dist_p₃_p₅ : 22 / 10 ≤ dist p₃ p₅ := dist_ge_22_10 (by norm_num)
lemma dist_p₄_p₅ : 22 / 10 ≤ dist p₄ p₅ := dist_ge_22_10 (by norm_num)

lemma dist_ge_two_of_balls_1_20 {u v u₀ v₀ : E} (hu : u ∈ Metric.ball u₀ (1 / 20))
    (hv : v ∈ Metric.ball v₀ (1 / 20)) (huv : 22 / 10 ≤ dist u₀ v₀) :
    (2 : ℝ) ≤ dist u v := by
  rw [Metric.mem_ball] at hu hv
  have htri : dist u₀ v₀ ≤ dist u₀ u + dist u v + dist v v₀ := by
    linarith [dist_triangle u₀ u v₀, dist_triangle u v v₀]
  rw [dist_comm u₀ u] at htri
  linarith

lemma dist_ge_two_of_ball_point {u u₀ v₀ : E} (hu : u ∈ Metric.ball u₀ (1 / 20))
    (huv : 22 / 10 ≤ dist u₀ v₀) :
    (2 : ℝ) ≤ dist u v₀ := by
  rw [Metric.mem_ball] at hu
  have htri : dist u₀ v₀ ≤ dist u₀ u + dist u v₀ := dist_triangle u₀ u v₀
  rw [dist_comm u₀ u] at htri
  linarith

lemma zero_lt_p : 0 < p := by
  set γ₁ : ℝ := ((volume : Measure E) A₁ / volume C).toReal
  set γ₂ : ℝ := ((volume : Measure E) A₂ / volume C).toReal
  set γ₃ : ℝ := ((volume : Measure E) A₃ / volume C).toReal
  set γ₄ : ℝ := ((volume : Measure E) A₄ / volume C).toReal
  have hA₁_pos : 0 < (volume : Measure E) A₁ := Metric.measure_ball_pos volume p₁ (by norm_num)
  have hA₂_pos : 0 < (volume : Measure E) A₂ := Metric.measure_ball_pos volume p₂ (by norm_num)
  have hA₃_pos : 0 < (volume : Measure E) A₃ := Metric.measure_ball_pos volume p₃ (by norm_num)
  have hA₄_pos : 0 < (volume : Measure E) A₄ := Metric.measure_ball_pos volume p₄ (by norm_num)
  have hγ₁_pos : 0 < γ₁ := (cond_measure_ge_div_C A₁_subset_C Subset.rfl measurableSet_ball hA₁_pos).1
  have hγ₂_pos : 0 < γ₂ := (cond_measure_ge_div_C A₂_subset_C Subset.rfl measurableSet_ball hA₂_pos).1
  have hγ₃_pos : 0 < γ₃ := (cond_measure_ge_div_C A₃_subset_C Subset.rfl measurableSet_ball hA₃_pos).1
  have hγ₄_pos : 0 < γ₄ := (cond_measure_ge_div_C A₄_subset_C Subset.rfl measurableSet_ball hA₄_pos).1
  have hg₄_one : ∀ c₁ ∈ A₁, ∀ c₂ ∈ A₂, ∀ c₃ ∈ A₃, ∀ c₄ ∈ A₄, g₄ c₁ c₂ c₃ c₄ = 1 := by
    intro c₁ hc₁ c₂ hc₂ c₃ hc₃ c₄ hc₄
    have hfits : fits5 ![c₁, c₂, c₃, c₄] := by
      refine ⟨p₅, p₅_mem_C, fun i => ?_⟩
      fin_cases i
      · exact dist_ge_two_of_ball_point hc₁ dist_p₁_p₅
      · exact dist_ge_two_of_ball_point hc₂ dist_p₂_p₅
      · exact dist_ge_two_of_ball_point hc₃ dist_p₃_p₅
      · exact dist_ge_two_of_ball_point hc₄ dist_p₄_p₅
    simp [g₄, hfits]
  have hg₃_lb : ∀ c₁ ∈ A₁, ∀ c₂ ∈ A₂, ∀ c₃ ∈ A₃, γ₄ ≤ g₃ c₁ c₂ c₃ := by
    intro c₁ hc₁ c₂ hc₂ c₃ hc₃
    have hA₄_sub : A₄ ⊆ feasible [c₁, c₂, c₃] := by
      intro c₄ hc₄
      rw [mem_feasible_iff]
      refine ⟨A₄_subset_C hc₄, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact dist_ge_two_of_balls_1_20 hc₄ hc₁ (by rw [dist_comm]; exact dist_p₁_p₄)
      · exact dist_ge_two_of_balls_1_20 hc₄ hc₂ (by rw [dist_comm]; exact dist_p₂_p₄)
      · exact dist_ge_two_of_balls_1_20 hc₄ hc₃ (by rw [dist_comm]; exact dist_p₃_p₄)
    have h := integral_cond_ge_mul hA₄_sub (feasible_subset_C _) measurableSet_ball
      hA₄_pos zero_le_one (measurable_g₄_slice c₁ c₂ c₃)
      (fun c₄ => (g₄_bounds c₁ c₂ c₃ c₄).1) (fun c₄ => (g₄_bounds c₁ c₂ c₃ c₄).2)
      (fun c₄ hc₄ => by rw [hg₄_one c₁ hc₁ c₂ hc₂ c₃ hc₃ c₄ hc₄])
    simpa [g₃, γ₄] using h
  have hg₂_lb : ∀ c₁ ∈ A₁, ∀ c₂ ∈ A₂, γ₄ * γ₃ ≤ g₂ c₁ c₂ := by
    intro c₁ hc₁ c₂ hc₂
    have hA₃_sub : A₃ ⊆ feasible [c₁, c₂] := by
      intro c₃ hc₃
      rw [mem_feasible_iff]
      refine ⟨A₃_subset_C hc₃, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact dist_ge_two_of_balls_1_20 hc₃ hc₁ (by rw [dist_comm]; exact dist_p₁_p₃)
      · exact dist_ge_two_of_balls_1_20 hc₃ hc₂ (by rw [dist_comm]; exact dist_p₂_p₃)
    exact integral_cond_ge_mul hA₃_sub (feasible_subset_C _) measurableSet_ball
      hA₃_pos hγ₄_pos.le (measurable_g₃_slice c₁ c₂)
      (fun c₃ => (g₃_bounds c₁ c₂ c₃).1) (fun c₃ => (g₃_bounds c₁ c₂ c₃).2)
      (fun c₃ hc₃ => hg₃_lb c₁ hc₁ c₂ hc₂ c₃ hc₃)
  have hg₁_lb : ∀ c₁ ∈ A₁, (γ₄ * γ₃) * γ₂ ≤ g₁ c₁ := by
    intro c₁ hc₁
    have hA₂_sub : A₂ ⊆ feasible [c₁] := by
      intro c₂ hc₂
      rw [mem_feasible_iff]
      refine ⟨A₂_subset_C hc₂, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact dist_ge_two_of_balls_1_20 hc₂ hc₁ (by rw [dist_comm]; exact dist_p₁_p₂)
    exact integral_cond_ge_mul hA₂_sub (feasible_subset_C _) measurableSet_ball
      hA₂_pos (mul_nonneg hγ₄_pos.le hγ₃_pos.le) (measurable_g₂_slice c₁)
      (fun c₂ => (g₂_bounds c₁ c₂).1) (fun c₂ => (g₂_bounds c₁ c₂).2)
      (fun c₂ hc₂ => hg₂_lb c₁ hc₁ c₂ hc₂)
  have hp_lb : ((γ₄ * γ₃) * γ₂) * γ₁ ≤ p := by
    rw [p_eq_integral_g₁]
    exact integral_cond_ge_mul A₁_subset_C Subset.rfl measurableSet_ball hA₁_pos
      (mul_nonneg (mul_nonneg hγ₄_pos.le hγ₃_pos.le) hγ₂_pos.le) measurable_g₁
      (fun c₁ => (g₁_bounds c₁).1) (fun c₁ => (g₁_bounds c₁).2) hg₁_lb
  have hprod_pos : 0 < ((γ₄ * γ₃) * γ₂) * γ₁ :=
    mul_pos (mul_pos (mul_pos hγ₄_pos hγ₃_pos) hγ₂_pos) hγ₁_pos
  linarith

end LowerBound

end MO499508

theorem OMA.solution : type_of% @OMA.S_mo_499508.main :=
  ⟨MO499508.zero_lt_p, MO499508.p_lt_one⟩
