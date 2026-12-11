import OMAStatements.S_mo_283297
import Mathlib.Analysis.ODE.ExistUnique

namespace OMA.Sol

open OMA.S_mo_283297
open Set Filter
open scoped Topology

noncomputable def lipConst (η α μ : ℝ) : NNReal :=
  ⟨max 1 ((3 / 2 + 2 * |α| + |μ|) / |η|), by positivity⟩

lemma norm_field_sub_le {η α μ : ℝ} (hη : η ≠ 0) {x : ℝ} (hx : x ∈ Span) (z₁ z₂ : Jet) :
    ‖field η α μ x z₁ - field η α μ x z₂‖ ≤ (lipConst η α μ : ℝ) * ‖z₁ - z₂‖ := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have h1 : |1 - x ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have h2 : |1 - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hb : |b α x| ≤ 1 / 2 + |α| := by
    calc |b α x| = |(1 - x ^ 2) / 2 + α * (1 - x)| := rfl
      _ ≤ |(1 - x ^ 2) / 2| + |α * (1 - x)| := abs_add_le _ _
      _ = |1 - x ^ 2| / |2| + |α| * |1 - x| := by rw [abs_div, abs_mul]
      _ = |1 - x ^ 2| / 2 + |α| * |1 - x| := by norm_num
      _ ≤ 1 / 2 + |α| * 1 := by gcongr
      _ = 1 / 2 + |α| := by ring
  have hxa : |x + α| ≤ 1 + |α| := by
    calc |x + α| ≤ |x| + |α| := abs_add_le _ _
      _ = x + |α| := by rw [abs_of_nonneg hx0]
      _ ≤ 1 + |α| := by linarith
  have hL1 : (1 : ℝ) ≤ lipConst η α μ := le_max_left _ _
  have hL2 : (3 / 2 + 2 * |α| + |μ|) / |η| ≤ lipConst η α μ := le_max_right _ _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hi : ∀ j : Fin 4, |(z₁ - z₂) j| ≤ ‖z₁ - z₂‖ := fun j => norm_le_pi_norm (z₁ - z₂) j
  fin_cases i
  · calc |field η α μ x z₁ 0 - field η α μ x z₂ 0| = |(z₁ - z₂) 1| := by simp [field]
      _ ≤ ‖z₁ - z₂‖ := hi 1
      _ ≤ (lipConst η α μ : ℝ) * ‖z₁ - z₂‖ := le_mul_of_one_le_left (norm_nonneg _) hL1
  · calc |field η α μ x z₁ 1 - field η α μ x z₂ 1| = |(z₁ - z₂) 2| := by simp [field]
      _ ≤ ‖z₁ - z₂‖ := hi 2
      _ ≤ (lipConst η α μ : ℝ) * ‖z₁ - z₂‖ := le_mul_of_one_le_left (norm_nonneg _) hL1
  · calc |field η α μ x z₁ 2 - field η α μ x z₂ 2| = |(z₁ - z₂) 3| := by simp [field]
      _ ≤ ‖z₁ - z₂‖ := hi 3
      _ ≤ (lipConst η α μ : ℝ) * ‖z₁ - z₂‖ := le_mul_of_one_le_left (norm_nonneg _) hL1
  · have hnum :
        |b α x * (z₁ 2 - z₂ 2) - (x + α) * (z₁ 1 - z₂ 1) + μ * (z₁ 0 - z₂ 0)| ≤
          (3 / 2 + 2 * |α| + |μ|) * ‖z₁ - z₂‖ := by
      calc |b α x * (z₁ 2 - z₂ 2) - (x + α) * (z₁ 1 - z₂ 1) + μ * (z₁ 0 - z₂ 0)|
          ≤ |b α x * (z₁ 2 - z₂ 2) - (x + α) * (z₁ 1 - z₂ 1)| + |μ * (z₁ 0 - z₂ 0)| :=
            abs_add_le _ _
        _ ≤ (|b α x * (z₁ 2 - z₂ 2)| + |(x + α) * (z₁ 1 - z₂ 1)|) + |μ * (z₁ 0 - z₂ 0)| := by
            gcongr; exact abs_sub _ _
        _ = |b α x| * |(z₁ - z₂) 2| + |x + α| * |(z₁ - z₂) 1| + |μ| * |(z₁ - z₂) 0| := by
            simp only [abs_mul, Pi.sub_apply]
        _ ≤ (1 / 2 + |α|) * ‖z₁ - z₂‖ + (1 + |α|) * ‖z₁ - z₂‖ + |μ| * ‖z₁ - z₂‖ := by
            gcongr <;> exact hi _
        _ = (3 / 2 + 2 * |α| + |μ|) * ‖z₁ - z₂‖ := by ring
    have hηpos : 0 < |η| := abs_pos.mpr hη
    have h3 : field η α μ x z₁ 3 - field η α μ x z₂ 3 =
        (b α x * (z₁ 2 - z₂ 2) - (x + α) * (z₁ 1 - z₂ 1) + μ * (z₁ 0 - z₂ 0)) / η := by
      simp [field]; ring
    calc |field η α μ x z₁ 3 - field η α μ x z₂ 3|
        = |(b α x * (z₁ 2 - z₂ 2) - (x + α) * (z₁ 1 - z₂ 1) + μ * (z₁ 0 - z₂ 0)) / η| := by
          rw [h3]
      _ = |b α x * (z₁ 2 - z₂ 2) - (x + α) * (z₁ 1 - z₂ 1) + μ * (z₁ 0 - z₂ 0)| / |η| :=
          abs_div _ _
      _ ≤ (3 / 2 + 2 * |α| + |μ|) * ‖z₁ - z₂‖ / |η| := by gcongr
      _ = ((3 / 2 + 2 * |α| + |μ|) / |η|) * ‖z₁ - z₂‖ := by ring
      _ ≤ (lipConst η α μ : ℝ) * ‖z₁ - z₂‖ := by gcongr

lemma lipschitz_field {η α μ : ℝ} (hη : η ≠ 0) {x : ℝ} (hx : x ∈ Span) :
    LipschitzWith (lipConst η α μ) (field η α μ x) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro z₁ z₂
  exact norm_field_sub_le hη hx z₁ z₂

lemma extend_coe {z : C(Span, Jet)} {x : ℝ} (hx : x ∈ Span) :
    extend z x = z ⟨x, hx⟩ := by
  simp [extend, Set.projIcc_of_mem _ hx]

lemma step_apply {η α μ : ℝ} (v : Jet) (z : C(Span, Jet)) (x : Span) :
    step η α μ v z x = v + ∫ τ in (0 : ℝ)..(x : ℝ), field η α μ τ (extend z τ) := rfl

lemma continuous_field_extend (η α μ : ℝ) (z : C(Span, Jet)) :
    Continuous (fun τ => field η α μ τ (extend z τ)) :=
  (fieldMap η α μ).continuous.comp (continuous_id.prodMk (extendMap z).continuous)

lemma norm_step_iterate_sub_le (η α μ : ℝ) (hη : η ≠ 0) (v : Jet) (z₁ z₂ : C(Span, Jet)) :
    ∀ (n : ℕ) (x : Span),
      ‖((step η α μ v)^[n] z₁) x - ((step η α μ v)^[n] z₂) x‖ ≤
        dist z₁ z₂ * ((lipConst η α μ : ℝ) * (x : ℝ)) ^ n / (Nat.factorial n : ℝ)
  | 0, x => by
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one]
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist x
  | n + 1, x => by
    have ih := norm_step_iterate_sub_le η α μ hη v z₁ z₂ n
    simp only [Function.iterate_succ', Function.comp_apply]
    set w₁ := (step η α μ v)^[n] z₁
    set w₂ := (step η α μ v)^[n] z₂
    have hdiff : step η α μ v w₁ x - step η α μ v w₂ x =
        ∫ τ in (0 : ℝ)..(x : ℝ),
          (field η α μ τ (extend w₁ τ) - field η α μ τ (extend w₂ τ)) := by
      rw [step_apply, step_apply, add_sub_add_left_eq_sub, intervalIntegral.integral_sub]
      · exact (continuous_field_extend η α μ w₁).intervalIntegrable _ _
      · exact (continuous_field_extend η α μ w₂).intervalIntegrable _ _
    rw [hdiff]
    let L : ℝ := lipConst η α μ
    let g : ℝ → ℝ := fun τ => dist z₁ z₂ * L ^ (n + 1) / (Nat.factorial n : ℝ) * τ ^ n
    have hbound : ‖∫ τ in (0 : ℝ)..(x : ℝ),
        (field η α μ τ (extend w₁ τ) - field η α μ τ (extend w₂ τ))‖ ≤
        ∫ τ in (0 : ℝ)..(x : ℝ), g τ := by
      refine intervalIntegral.norm_integral_le_of_norm_le x.property.1 (Eventually.of_forall ?_)
        ((by fun_prop : Continuous g).intervalIntegrable _ _)
      intro τ hτ
      have hτ_span : τ ∈ Span := ⟨hτ.1.le, hτ.2.trans x.property.2⟩
      rw [extend_coe hτ_span, extend_coe hτ_span]
      calc ‖field η α μ τ (w₁ ⟨τ, hτ_span⟩) - field η α μ τ (w₂ ⟨τ, hτ_span⟩)‖
          ≤ L * ‖w₁ ⟨τ, hτ_span⟩ - w₂ ⟨τ, hτ_span⟩‖ := norm_field_sub_le hη hτ_span _ _
        _ ≤ L * (dist z₁ z₂ * (L * τ) ^ n / (Nat.factorial n : ℝ)) := by
            gcongr
            exact ih ⟨τ, hτ_span⟩
        _ = g τ := by simp only [g]; ring
    refine hbound.trans_eq ?_
    simp only [g, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    dsimp only [L]
    field_simp
    ring

lemma lipschitz_step {η α μ : ℝ} (hη : η ≠ 0) (v : Jet) :
    LipschitzWith (lipConst η α μ) (step η α μ v) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  rw [ContinuousMap.dist_le (by positivity)]
  intro x
  have h := norm_step_iterate_sub_le η α μ hη v z₁ z₂ 1 x
  simp only [Function.iterate_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
  rw [dist_eq_norm]
  calc ‖step η α μ v z₁ x - step η α μ v z₂ x‖
      ≤ dist z₁ z₂ * ((lipConst η α μ : ℝ) * (x : ℝ)) := h
    _ ≤ dist z₁ z₂ * ((lipConst η α μ : ℝ) * 1) := by
        gcongr
        exact x.property.2
    _ = (lipConst η α μ : ℝ) * dist z₁ z₂ := by ring

lemma step_converges {η α μ : ℝ} (hη : η ≠ 0) (v : Jet) :
    ∃ p : C(Span, Jet),
      Tendsto (fun n => (step η α μ v)^[n] (ContinuousMap.const _ v)) atTop (𝓝 p) ∧
      p zeroEnd = v ∧
      ∀ x ∈ Span, HasDerivWithinAt (extend p) (field η α μ x (extend p x)) Span x := by
  let z₀ : C(Span, Jet) := ContinuousMap.const _ v
  let L : ℝ := lipConst η α μ
  have hdist : ∀ n : ℕ,
      dist ((step η α μ v)^[n] z₀) ((step η α μ v)^[n + 1] z₀) ≤
        dist (step η α μ v z₀) z₀ * (L ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    rw [dist_comm, ContinuousMap.dist_le (by positivity)]
    intro x
    rw [Function.iterate_succ_apply, dist_eq_norm]
    have h := norm_step_iterate_sub_le η α μ hη v (step η α μ v z₀) z₀ n x
    have hLx : ((lipConst η α μ : ℝ) * (x : ℝ)) ^ n ≤ L ^ n := by
      gcongr
      · exact mul_nonneg (lipConst η α μ).coe_nonneg x.property.1
      · calc (lipConst η α μ : ℝ) * (x : ℝ) ≤ L * 1 := by gcongr; exact x.property.2
          _ = L := mul_one _
    calc ‖((step η α μ v)^[n] (step η α μ v z₀)) x - ((step η α μ v)^[n] z₀) x‖
        ≤ dist (step η α μ v z₀) z₀ * ((lipConst η α μ : ℝ) * (x : ℝ)) ^ n / (Nat.factorial n : ℝ) := h
      _ ≤ dist (step η α μ v z₀) z₀ * L ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = dist (step η α μ v z₀) z₀ * (L ^ n / (Nat.factorial n : ℝ)) := by ring
  have hsum : Summable (fun n => dist ((step η α μ v)^[n] z₀) ((step η α μ v)^[n + 1] z₀)) :=
    Summable.of_nonneg_of_le (fun _ => dist_nonneg) hdist
      ((Real.summable_pow_div_factorial L).mul_left (dist (step η α μ v z₀) z₀))
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  have hfix : step η α μ v p = p := by
    have h1 : Tendsto (fun n => step η α μ v ((step η α μ v)^[n] z₀)) atTop (𝓝 (step η α μ v p)) :=
      (lipschitz_step hη v).continuous.continuousAt.tendsto.comp hp
    have h2 : Tendsto (fun n => step η α μ v ((step η α μ v)^[n] z₀)) atTop (𝓝 p) :=
      (hp.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h1 h2
  refine ⟨p, hp, ?_, ?_⟩
  · rw [← hfix, step_apply]
    simp [zeroEnd]
  · intro x hx
    have hpic : HasDerivWithinAt (ODE.picard (field η α μ) 0 v (extend p))
        (field η α μ x (extend p x)) Span x :=
      ODE.hasDerivWithinAt_picard_Icc (f := field η α μ) (u := univ)
        (α := extend p) zeroEnd.property
        (fieldMap η α μ).continuous.continuousOn (extendMap p).continuous.continuousOn
        (fun _ _ => mem_univ _) v hx
    refine hpic.congr (fun t ht => ?_) ?_
    · have hpt : ODE.picard (field η α μ) 0 v (extend p) t = (step η α μ v p) ⟨t, ht⟩ := rfl
      rw [hpt, hfix, extend_coe ht]
    · have hpx : ODE.picard (field η α μ) 0 v (extend p) x = (step η α μ v p) ⟨x, hx⟩ := rfl
      rw [hpx, hfix, extend_coe hx]

lemma hasDerivWithinAt_b (α x : ℝ) :
    HasDerivWithinAt (fun t => b α t) (-x - α) Span x := by
  have h1 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / 2) (-x) x := by
    have hpow := hasDerivAt_pow 2 x
    have hdiv := ((hasDerivAt_const x (1 : ℝ)).sub hpow).div_const 2
    exact hdiv.congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun t : ℝ => α * (1 - t)) (-α) x := by
    have hmul := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul α
    exact hmul.congr_deriv (by ring)
  have h12 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / 2 + α * (1 - t)) (-x - α) x :=
    (h1.add h2).congr_deriv (by ring)
  simpa only [b] using h12.hasDerivWithinAt

lemma hasDerivWithinAt_iff_field {η α μ : ℝ} {u : ℝ → Jet} :
    (∀ x ∈ Span, HasDerivWithinAt u (field η α μ x (u x)) Span x) ↔
    (∀ x ∈ Span,
      HasDerivWithinAt (fun t => u t 0) (u x 1) Span x ∧
      HasDerivWithinAt (fun t => u t 1) (u x 2) Span x ∧
      HasDerivWithinAt (fun t => u t 2) (u x 3) Span x ∧
      HasDerivWithinAt (fun t => u t 3)
        ((derivWithin (fun t => b α t * u t 1) Span x + μ * u x 0) / η) Span x) := by
  constructor
  · intro h x hx
    have hpi := hasDerivWithinAt_pi.mp (h x hx)
    have h1 : HasDerivWithinAt (fun t => u t 1) (u x 2) Span x := hpi 1
    have hmul : HasDerivWithinAt (fun t => b α t * u t 1) ((-x - α) * u x 1 + b α x * u x 2) Span x :=
      (hasDerivWithinAt_b α x).mul h1
    have hd : derivWithin (fun t => b α t * u t 1) Span x = b α x * u x 2 - (x + α) * u x 1 := by
      rw [hmul.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
      ring
    refine ⟨hpi 0, h1, hpi 2, ?_⟩
    rw [hd]
    simpa [field] using hpi 3
  · intro h x hx
    rcases h x hx with ⟨h0, h1, h2, h3⟩
    have hmul : HasDerivWithinAt (fun t => b α t * u t 1) ((-x - α) * u x 1 + b α x * u x 2) Span x :=
      (hasDerivWithinAt_b α x).mul h1
    have hd : derivWithin (fun t => b α t * u t 1) Span x = b α x * u x 2 - (x + α) * u x 1 := by
      rw [hmul.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
      ring
    rw [hd] at h3
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · simpa [field] using h3

lemma field_linear (η α μ x c d : ℝ) (p q : Jet) :
    field η α μ x (c • p + d • q) = c • field η α μ x p + d • field η α μ x q := by
  ext i
  fin_cases i <;> simp [field]; ring

lemma ode_unique_on_Span {η α μ : ℝ} (hη : η ≠ 0) {u w : ℝ → Jet}
    (hu : ∀ x ∈ Span, HasDerivWithinAt u (field η α μ x (u x)) Span x)
    (hw : ∀ x ∈ Span, HasDerivWithinAt w (field η α μ x (w x)) Span x)
    (h0 : u 0 = w 0) :
    Set.EqOn u w Span := by
  refine ODE_solution_unique_of_mem_Icc_right (K := lipConst η α μ) (s := fun _ => univ)
    (fun t ht => (lipschitz_field hη ⟨ht.1, ht.2.le⟩).lipschitzOnWith)
    (fun t ht => (hu t ht).continuousWithinAt) ?_ (fun _ _ => mem_univ _)
    (fun t ht => (hw t ht).continuousWithinAt) ?_ (fun _ _ => mem_univ _) h0
  · intro t ht
    have hmem : Span ∈ 𝓝[Ici t] t := by
      refine mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)) ?_
      intro y hy
      exact ⟨ht.1.trans hy.1, hy.2.le⟩
    exact (hu t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin hmem
  · intro t ht
    have hmem : Span ∈ 𝓝[Ici t] t := by
      refine mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)) ?_
      intro y hy
      exact ⟨ht.1.trans hy.1, hy.2.le⟩
    exact (hw t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin hmem

lemma coord_zero_of_next_deriv {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Span, f x = 0)
    (hfg : ∀ x ∈ Span, HasDerivWithinAt f (g x) Span x) :
    ∀ x ∈ Span, g x = 0 := by
  intro x hx
  have h0 : HasDerivWithinAt f 0 Span x :=
    (hasDerivWithinAt_const x Span (0 : ℝ)).congr (fun t ht => hf t ht) (hf x hx)
  rw [← (hfg x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx),
    h0.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]

lemma zero_at_origin_of_coord0_zero {η α μ : ℝ} {u : ℝ → Jet}
    (hu : ∀ x ∈ Span, HasDerivWithinAt u (field η α μ x (u x)) Span x)
    (h0 : ∀ x ∈ Span, u x 0 = 0) :
    u 0 2 = 0 ∧ u 0 3 = 0 := by
  have hderiv := hasDerivWithinAt_iff_field.mp hu
  have h1 : ∀ x ∈ Span, u x 1 = 0 :=
    coord_zero_of_next_deriv h0 (fun x hx => (hderiv x hx).1)
  have h2 : ∀ x ∈ Span, u x 2 = 0 :=
    coord_zero_of_next_deriv h1 (fun x hx => (hderiv x hx).2.1)
  have h3 : ∀ x ∈ Span, u x 3 = 0 :=
    coord_zero_of_next_deriv h2 (fun x hx => (hderiv x hx).2.2.1)
  exact ⟨h2 0 zeroEnd.property, h3 0 zeroEnd.property⟩

end OMA.Sol

theorem OMA.solution : type_of% @OMA.S_mo_283297.main := by
  intro η α μ hη
  obtain ⟨p, hp_lim, hp0, hp_ode⟩ := OMA.Sol.step_converges hη OMA.S_mo_283297.curvature
  obtain ⟨q, hq_lim, hq0, hq_ode⟩ := OMA.Sol.step_converges hη OMA.S_mo_283297.shear
  refine ⟨p, q, hp_lim, hq_lim, ?_⟩
  have hp0' : OMA.S_mo_283297.extend p 0 = OMA.S_mo_283297.curvature := by
    rw [OMA.Sol.extend_coe (x := (0 : ℝ)) OMA.S_mo_283297.zeroEnd.property]; exact hp0
  have hq0' : OMA.S_mo_283297.extend q 0 = OMA.S_mo_283297.shear := by
    rw [OMA.Sol.extend_coe (x := (0 : ℝ)) OMA.S_mo_283297.zeroEnd.property]; exact hq0
  have hp1 : OMA.S_mo_283297.extend p 1 = p OMA.S_mo_283297.oneEnd :=
    OMA.Sol.extend_coe (x := (1 : ℝ)) OMA.S_mo_283297.oneEnd.property
  have hq1 : OMA.S_mo_283297.extend q 1 = q OMA.S_mo_283297.oneEnd :=
    OMA.Sol.extend_coe (x := (1 : ℝ)) OMA.S_mo_283297.oneEnd.property
  constructor
  · rintro ⟨u, ⟨x₀, hx₀, hux₀⟩, hu00, hu01, hu12, hu13, hu_ode⟩
    have hu_field : ∀ x ∈ OMA.S_mo_283297.Span,
        HasDerivWithinAt u (OMA.S_mo_283297.field η α μ x (u x)) OMA.S_mo_283297.Span x :=
      OMA.Sol.hasDerivWithinAt_iff_field.mpr hu_ode
    let c : ℝ := u 0 2
    let d : ℝ := u 0 3
    let w : ℝ → OMA.S_mo_283297.Jet :=
      fun x => c • OMA.S_mo_283297.extend p x + d • OMA.S_mo_283297.extend q x
    have hw_field : ∀ x ∈ OMA.S_mo_283297.Span,
        HasDerivWithinAt w (OMA.S_mo_283297.field η α μ x (w x)) OMA.S_mo_283297.Span x := by
      intro x hx
      rw [OMA.Sol.field_linear]
      exact ((hp_ode x hx).const_smul c).add ((hq_ode x hx).const_smul d)
    have hw0 : u 0 = w 0 := by
      ext i
      fin_cases i <;> simp [w, hp0', hq0', OMA.S_mo_283297.curvature, OMA.S_mo_283297.shear,
        hu00, hu01, c, d]
    have heq : Set.EqOn u w OMA.S_mo_283297.Span :=
      OMA.Sol.ode_unique_on_Span hη hu_field hw_field hw0
    have hcd : c ≠ 0 ∨ d ≠ 0 := by
      by_contra h
      push Not at h
      have hu0x : u x₀ = 0 := by
        rw [heq hx₀]
        simp [w, h.1, h.2]
      exact hux₀ (by simp [hu0x])
    have hw1 : w 1 = u 1 := (heq OMA.S_mo_283297.oneEnd.property).symm
    have heq2 : c * p OMA.S_mo_283297.oneEnd 2 + d * q OMA.S_mo_283297.oneEnd 2 = 0 := by
      have := congr_fun hw1 2
      simpa [w, hp1, hq1, hu12] using this
    have heq3 : c * p OMA.S_mo_283297.oneEnd 3 + d * q OMA.S_mo_283297.oneEnd 3 = 0 := by
      have := congr_fun hw1 3
      simpa [w, hp1, hq1, hu13] using this
    rw [OMA.S_mo_283297.shootingDet]
    rcases hcd with hc | hd
    · have : c * (p OMA.S_mo_283297.oneEnd 2 * q OMA.S_mo_283297.oneEnd 3 -
          q OMA.S_mo_283297.oneEnd 2 * p OMA.S_mo_283297.oneEnd 3) = 0 := by
        linear_combination q OMA.S_mo_283297.oneEnd 3 * heq2 -
          q OMA.S_mo_283297.oneEnd 2 * heq3
      exact (mul_eq_zero.mp this).resolve_left hc
    · have : d * (p OMA.S_mo_283297.oneEnd 2 * q OMA.S_mo_283297.oneEnd 3 -
          q OMA.S_mo_283297.oneEnd 2 * p OMA.S_mo_283297.oneEnd 3) = 0 := by
        linear_combination p OMA.S_mo_283297.oneEnd 2 * heq3 -
          p OMA.S_mo_283297.oneEnd 3 * heq2
      exact (mul_eq_zero.mp this).resolve_left hd
  · intro hdet
    rw [OMA.S_mo_283297.shootingDet] at hdet
    have hcoeff : ∃ c d : ℝ, (c ≠ 0 ∨ d ≠ 0) ∧
        c * p OMA.S_mo_283297.oneEnd 2 + d * q OMA.S_mo_283297.oneEnd 2 = 0 ∧
        c * p OMA.S_mo_283297.oneEnd 3 + d * q OMA.S_mo_283297.oneEnd 3 = 0 := by
      by_cases h2 : p OMA.S_mo_283297.oneEnd 2 = 0 ∧ q OMA.S_mo_283297.oneEnd 2 = 0
      · by_cases h3 : p OMA.S_mo_283297.oneEnd 3 = 0 ∧ q OMA.S_mo_283297.oneEnd 3 = 0
        · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩ <;> simp [h2.1, h3.1]
        · refine ⟨q OMA.S_mo_283297.oneEnd 3, -p OMA.S_mo_283297.oneEnd 3, ?_, ?_, ?_⟩
          · push Not at h3
            by_cases hp3 : p OMA.S_mo_283297.oneEnd 3 = 0
            · exact Or.inl (h3 hp3)
            · exact Or.inr (neg_ne_zero.mpr hp3)
          · simp [h2.1, h2.2]
          · ring
      · refine ⟨q OMA.S_mo_283297.oneEnd 2, -p OMA.S_mo_283297.oneEnd 2, ?_, ?_, ?_⟩
        · push Not at h2
          by_cases hp2 : p OMA.S_mo_283297.oneEnd 2 = 0
          · exact Or.inl (h2 hp2)
          · exact Or.inr (neg_ne_zero.mpr hp2)
        · ring
        · linear_combination -hdet
    rcases hcoeff with ⟨c, d, hcd, hc2, hc3⟩
    let u : ℝ → OMA.S_mo_283297.Jet :=
      fun x => c • OMA.S_mo_283297.extend p x + d • OMA.S_mo_283297.extend q x
    have hu_field : ∀ x ∈ OMA.S_mo_283297.Span,
        HasDerivWithinAt u (OMA.S_mo_283297.field η α μ x (u x)) OMA.S_mo_283297.Span x := by
      intro x hx
      rw [OMA.Sol.field_linear]
      exact ((hp_ode x hx).const_smul c).add ((hq_ode x hx).const_smul d)
    refine ⟨u, ?_, ?_, ?_, ?_, ?_, OMA.Sol.hasDerivWithinAt_iff_field.mp hu_field⟩
    · by_contra hzero
      push Not at hzero
      have h03 := OMA.Sol.zero_at_origin_of_coord0_zero hu_field hzero
      have hu02 : u 0 2 = c := by
        simp [u, hp0', hq0', OMA.S_mo_283297.curvature, OMA.S_mo_283297.shear]
      have hu03 : u 0 3 = d := by
        simp [u, hp0', hq0', OMA.S_mo_283297.curvature, OMA.S_mo_283297.shear]
      rcases hcd with hc | hd
      · exact hc (hu02.symm.trans h03.1)
      · exact hd (hu03.symm.trans h03.2)
    · simp [u, hp0', hq0', OMA.S_mo_283297.curvature, OMA.S_mo_283297.shear]
    · simp [u, hp0', hq0', OMA.S_mo_283297.curvature, OMA.S_mo_283297.shear]
    · simpa [u, hp1, hq1] using hc2
    · simpa [u, hp1, hq1] using hc3
