import OMAStatements.S_mo_233216

namespace OMA.ThresholdCounterexample
open MeasureTheory Set

abbrev E3 := ℝ × ℝ × ℝ

def Llin : E3 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  map_add' := by
    intro p q
    ext i
    fin_cases i <;> simp
  map_smul' := by
    intro c p
    ext i
    fin_cases i <;> simp
  left_inv := by
    intro p
    simp
  right_inv := by
    intro v
    ext i
    fin_cases i <;> simp

noncomputable def L : E3 ≃L[ℝ] (Fin 3 → ℝ) := Llin.toContinuousLinearEquiv

/-- The family `y^2 + z^2 + e * x^2`. -/
noncomputable def q (e : ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.C e * MvPolynomial.X 0 ^ 2

private lemma q_hom (e : ℝ) : (q e).IsHomogeneous 2 := by
  unfold q
  refine ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow 2).add
    ((MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)).pow 2) |>.add ?_
  have h := (MvPolynomial.isHomogeneous_C (Fin 3) e).mul
    ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow 2)
  simpa using h

noncomputable def form (e : ℝ) : OMA.S_mo_233216.Form 3 2 := ⟨q e, q_hom e⟩

noncomputable def fe (e : ℝ) (p : E3) : ℝ := p.2.1 ^ 2 + p.2.2 ^ 2 + e * p.1 ^ 2

lemma eval_q (e : ℝ) : (fun x : E3 => MvPolynomial.eval (L x) (form e).val) = fe e := by
  funext p
  simp [form, q, L, Llin, fe]

lemma form_continuous :
    @Continuous ℝ (OMA.S_mo_233216.Form 3 2) _ (OMA.S_mo_233216.coeffTopology 3 2) form := by
  refine continuous_induced_rng.2 (continuous_pi fun d => ?_)
  simp only [Function.comp_def, form, q, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
  fun_prop

abbrev E2 := ℝ × ℝ

private instance : (volume : Measure E2).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private instance : (volume : Measure E3).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

-- In dimension d + 1, the radial integration weight is t ^ d.
lemma radial_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℕ} (hd : Module.finrank ℝ E = d + 1)
    {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun x : E => ‖x‖ ^ (-s)) (Metric.ball 0 r) μ ↔ s < (d : ℝ) + 1 := by
  rw [integrableOn_fun_norm_addHaar μ (f := fun t => t ^ (-s)), hd, Nat.add_sub_cancel]
  have h : EqOn (fun x : ℝ => x ^ d • x ^ (-s))
      (fun x => x ^ ((d : ℝ) - s)) (Ioo 0 r) := by
    intro x hx
    dsimp
    rw [← Real.rpow_natCast, ← Real.rpow_add hx.1, sub_eq_add_neg]
  rw [integrableOn_congr_fun h measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  constructor <;> intro h <;> linarith

lemma norm_prod_sq {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (p : A × B) : ‖p‖ ^ 2 = max (‖p.1‖ ^ 2) (‖p.2‖ ^ 2) := by
  rw [Prod.norm_def]
  rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨hl, hle⟩ | ⟨hr, hlt⟩
  · rw [hl, max_eq_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hle)]
  · rw [hr, max_eq_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hlt.le)]

noncomputable def g (p : E2) : ℝ := p.1 ^ 2 + p.2 ^ 2

lemma g_bounds (p : E2) : ‖p‖ ^ 2 ≤ g p ∧ g p ≤ 2 * ‖p‖ ^ 2 := by
  rw [norm_prod_sq]
  simp only [Real.norm_eq_abs, sq_abs, g]
  constructor
  · exact max_le (by linarith [sq_nonneg p.2]) (by linarith [sq_nonneg p.1])
  · linarith [le_max_left (p.1 ^ 2) (p.2 ^ 2), le_max_right (p.1 ^ 2) (p.2 ^ 2)]

lemma sq_rpow (t s : ℝ) (ht : 0 ≤ t) :
    (t ^ 2) ^ (-s) = t ^ (-(2 * s)) := by
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]
  norm_num [mul_neg]

lemma scaled_sq_rpow (c t s : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (c * t ^ 2) ^ (-s) = c ^ (-s) * t ^ (-(2 * s)) := by
  rw [Real.mul_rpow hc (sq_nonneg t), sq_rpow t s ht]

lemma zero_null (e : ℝ) (he : 0 ≤ e) (r : ℝ) :
    volume (Metric.ball (0 : E3) r ∩ fe e ⁻¹' {0}) = 0 := by
  have hnull : volume (univ ×ˢ (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) : Set E3) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  refine measure_mono_null ?_ hnull
  rintro p ⟨_, hp⟩
  simp only [mem_preimage, mem_singleton_iff, fe] at hp
  have : p.2.1 ^ 2 = 0 := by
    nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2, mul_nonneg he (sq_nonneg p.1)]
  simp [show p.2.1 = 0 by simpa using this]

lemma fe_meas (e s : ℝ) : Measurable (fun p : E3 => |fe e p| ^ (-s)) := by
  unfold fe
  fun_prop

lemma g_meas (s : ℝ) : Measurable (fun p : E2 => |g p| ^ (-s)) := by
  unfold g
  fun_prop

-- The degenerate form is a positive quadratic in the last two coordinates.
lemma pair_integrable_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (fun p : E2 => |g p| ^ (-s)) (Metric.ball 0 r) ↔ s < 1 := by
  have hd : Module.finrank ℝ E2 = 1 + 1 := by
    simp [E2, Module.finrank_prod, Module.finrank_self]
  have hrad := radial_iff (volume : Measure E2) hd hr (2 * s)
  have hne : ∀ᵐ p : E2 ∂(volume.restrict (Metric.ball 0 r)), p ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  constructor
  · intro h
    have h' : IntegrableOn (fun p : E2 => ‖p‖ ^ (-(2 * s))) (Metric.ball 0 r) := by
      have hm : Measurable (fun p : E2 => ‖p‖ ^ (-(2 * s))) := by fun_prop
      refine Integrable.mono' (h.const_mul (2 ^ s)) hm.aestronglyMeasurable ?_
      filter_upwards [hne] with p hp
      have hnorm := norm_pos_iff.mpr hp
      have hg : 0 < g p := (sq_pos_of_pos hnorm).trans_le (g_bounds p).1
      have hpow := Real.rpow_le_rpow_of_nonpos hg (g_bounds p).2 (neg_nonpos.mpr hs.le)
      rw [scaled_sq_rpow 2 ‖p‖ s (by norm_num) hnorm.le] at hpow
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnorm.le _), abs_of_pos hg]
      have hcancel : (2 : ℝ) ^ s * 2 ^ (-s) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      simpa only [← mul_assoc, hcancel, one_mul] using
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)
    have := hrad.mp h'
    norm_num at this
    linarith
  · intro h
    refine Integrable.mono' (hrad.mpr (by norm_num; linarith)) (g_meas s).aestronglyMeasurable ?_
    filter_upwards [hne] with p hp
    have hnorm := norm_pos_iff.mpr hp
    have hg : 0 < g p := (sq_pos_of_pos hnorm).trans_le (g_bounds p).1
    have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnorm)
      (g_bounds p).1 (neg_nonpos.mpr hs.le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos hg]
    rwa [sq_rpow ‖p‖ s hnorm.le] at hpow

lemma zero_integrable_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (fun p : E3 => |fe 0 p| ^ (-s)) (Metric.ball 0 r) ↔ s < 1 := by
  have heq : (fun p : E3 => |fe 0 p| ^ (-s)) = fun p => |g p.2| ^ (-s) := by
    funext p
    simp [fe, g]
  have hball : Metric.ball (0 : E3) r =
      Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : E2) r := (ball_prod_same 0 0 r).symm
  rw [heq, hball, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← pair_integrable_iff hr hs, IntegrableOn]
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ) r)) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top.ne)
  exact ⟨fun h => h.of_comp_snd (by simp [Measure.restrict_eq_zero, hr]), fun h => h.comp_snd _⟩

-- A positive coefficient on the first coordinate gives a three-dimensional bound.
lemma adm_pos (e : ℝ) (he : 0 < e) : OMA.S_mo_233216.admissible volume (fe e) (5 / 4) := by
  refine ⟨by norm_num, 1, one_pos, zero_null e he.le 1, ?_⟩
  set c := min 1 e
  have hc : 0 < c := lt_min one_pos he
  have hd : Module.finrank ℝ E3 = 2 + 1 := by
    norm_num [E3, Module.finrank_prod, Module.finrank_self]
  have hrad := (radial_iff (volume : Measure E3) hd one_pos (2 * (5 / 4))).mpr (by norm_num)
  refine Integrable.mono' (hrad.const_mul (c ^ (-(5 / 4 : ℝ)))) (fe_meas e _).aestronglyMeasurable ?_
  have hne : ∀ᵐ p : E3 ∂(volume.restrict (Metric.ball 0 1)), p ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  filter_upwards [hne] with p hp
  have hnorm := norm_pos_iff.mpr hp
  have hbound : c * ‖p‖ ^ 2 ≤ fe e p := by
    rw [norm_prod_sq, mul_max_of_nonneg _ _ hc.le]
    apply max_le
    · rw [Real.norm_eq_abs, sq_abs]
      unfold fe
      nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right (1 : ℝ) e)) (sq_nonneg p.1)]
    · have h := mul_le_mul_of_nonneg_left (g_bounds p.2).1 hc.le
      have h' := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) e)
        (show 0 ≤ g p.2 by unfold g; positivity)
      unfold g at h'
      unfold fe
      linarith [h.trans h', mul_nonneg he.le (sq_nonneg p.1)]
  have hbase := mul_pos hc (sq_pos_of_pos hnorm)
  have hpow := Real.rpow_le_rpow_of_nonpos hbase hbound (by norm_num : -(5 / 4 : ℝ) ≤ 0)
  rw [scaled_sq_rpow c ‖p‖ (5 / 4) hc.le hnorm.le] at hpow
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_pos (hbase.trans_le hbound)]

lemma lub_zero : IsLUB {s | OMA.S_mo_233216.admissible volume (fe 0) s} 1 := by
  constructor
  · rintro s ⟨hs, r, hr, _, hint⟩
    exact ((zero_integrable_iff hr hs).mp hint).le
  · intro b hb
    by_contra hb1
    have hlt : b < 1 := lt_of_not_ge hb1
    let s := max ((b + 1) / 2) (1 / 2)
    have hs : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hs1 : s < 1 := max_lt (by linarith) (by norm_num)
    have hbs := hb ⟨hs, 1, one_pos, zero_null 0 le_rfl 1,
      (zero_integrable_iff one_pos hs).mpr hs1⟩
    linarith [le_max_left ((b + 1) / 2) (1 / 2)]

end OMA.ThresholdCounterexample

open OMA.ThresholdCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_233216.main := by
  intro h
  have hU := h 3 2 E3 L MeasureTheory.volume
  have hpre := (@continuous_def _ _ _ (OMA.S_mo_233216.coeffTopology 3 2) form).1 form_continuous _ hU
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hpre 0 (by
    show IsLUB _ 1
    rw [eval_q]
    exact lub_zero)
  have hmem : d / 2 ∈ Metric.ball (0 : ℝ) d := by
    rw [Real.ball_eq_Ioo]
    constructor <;> linarith
  have hl := hball hmem
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hl
  rw [eval_q] at hl
  have := hl.1 (adm_pos (d / 2) (by linarith))
  norm_num at this
