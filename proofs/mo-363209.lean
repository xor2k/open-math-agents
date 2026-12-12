import OMAStatements.S_mo_363209

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

namespace OMA.BridgeProof
open OMA.S_mo_363209
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private def bridge (B : ℝ≥0 → Ω → ℝ) (t : unitInterval) (ω : Ω) : ℝ :=
  B (time t) ω - (t : ℝ) * B 1 ω

private theorem continuous_time : Continuous time := by
  exact continuous_subtype_val.subtype_mk _

omit [MeasurableSpace Ω] in
private theorem continuous_bridge (hc : ∀ ω, Continuous fun t => B t ω) (ω : Ω) :
    Continuous fun t => bridge B t ω :=
  ((hc ω).comp continuous_time).sub (continuous_subtype_val.mul continuous_const)

private theorem measurable_bridge (hm : ∀ t, Measurable (B t)) (t : unitInterval) :
    Measurable (bridge B t) :=
  (hm (time t)).sub (measurable_const.mul (hm 1))

private theorem gaussian_pair (h : IsPreBrownianReal B P) (I : Finset unitInterval) :
    HasGaussianLaw (fun ω => ((fun t : I => bridge B t ω), fun _ : Unit => B 1 ω)) P := by
  classical
  let S : Finset ℝ≥0 := insert 1 (I.image time)
  let e : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨1, Finset.mem_insert_self _ _⟩
  let b (t : I) : (S → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj ⟨time t, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ t.2)⟩
      - (t.val : ℝ) • e
  let L := (ContinuousLinearMap.pi b).prod (ContinuousLinearMap.pi (fun _ : Unit => e))
  simpa [L, b, e, bridge, Function.comp_def] using ((h.hasLaw S).hasGaussianLaw.map L)

private theorem endpoint_cov [IsProbabilityMeasure P] (h : IsPreBrownianReal B P)
    (t : unitInterval) : cov[bridge B t, B 1; P] = 0 := by
  have lp (u : ℝ≥0) : MemLp (B u) 2 P :=
    (h.hasLaw_eval u).hasGaussianLaw.memLp (by simp)
  have ht : time t ≤ 1 := t.2.2
  change cov[B (time t) - (fun ω => (t : ℝ) * B 1 ω), B 1; P] = 0
  rw [covariance_sub_left (lp _) ((lp 1).const_mul _) (lp 1),
    covariance_const_mul_left, h.covariance_eval, h.covariance_eval, min_eq_left ht, min_self]
  change (t : ℝ) - (t : ℝ) * 1 = 0
  ring

private abbrev Path := {f : unitInterval → ℝ // Continuous f}

private def path (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t => B t ω) (ω : Ω) :
    Path := ⟨fun t => bridge B t ω, continuous_bridge hc ω⟩

private theorem measurable_path (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) : Measurable (path B hc) :=
  (measurable_pi_lambda _ (measurable_bridge hm)).subtype_mk

private theorem indep_path [IsProbabilityMeasure P] (h : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω) :
    IndepFun (path B hc) (B 1) P := by
  have hi : IndepFun (fun ω t => bridge B t ω) (B 1) P := by
    refine IndepFun.process_indepFun (measurable_bridge hm) (hm 1) fun I => ?_
    have hj := (gaussian_pair h I).indepFun_of_covariance_eval
      (fun (t : I) (_ : Unit) => endpoint_cov h t)
    exact hj.comp measurable_id (measurable_pi_apply ())
  unfold IndepFun at hi ⊢
  change Indep (MeasurableSpace.comap (path B hc) (MeasurableSpace.comap Subtype.val _))
    (MeasurableSpace.comap (B 1) _) P
  rw [MeasurableSpace.comap_comp]
  exact hi

private def density (σ : ℝ) (t : unitInterval) (p : Path × ℝ) : ℝ :=
  Real.exp (σ * p.1.val t + (t : ℝ) * Real.log p.2)

private theorem continuous_density (σ : ℝ) (p : Path × ℝ) :
    Continuous fun t => density σ t p :=
  Real.continuous_exp.comp
    ((continuous_const.mul p.1.2).add (continuous_subtype_val.mul continuous_const))

private theorem measurable_density (σ : ℝ) : Measurable (Function.uncurry (density σ)) := by
  refine measurable_uncurry_of_continuous_of_measurable (continuous_density σ) fun t => ?_
  have h : Measurable (fun p : Path × ℝ => p.1.val t) :=
    (measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_fst)
  exact ((measurable_const.mul h).add
    (measurable_const.mul (Real.measurable_log.comp measurable_snd))).exp

private theorem gaussian_bridge [IsProbabilityMeasure P] (h : IsPreBrownianReal B P)
    (t : unitInterval) : HasGaussianLaw (bridge B t) P := by
  classical
  let I : Finset unitInterval := {t}
  let L : ((I → ℝ) × (Unit → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj ⟨t, by simp [I]⟩).comp (ContinuousLinearMap.fst ℝ _ _)
  simpa [L, Function.comp_def] using (gaussian_pair h I).map L

private theorem bridge_map [IsProbabilityMeasure P] (h : IsPreBrownianReal B P)
    (t : unitInterval) :
    P.map (bridge B t) = gaussianReal 0 ((t : ℝ) - (t : ℝ)^2).toNNReal := by
  have int (u : ℝ≥0) : Integrable (B u) P := (h.hasLaw_eval u).hasGaussianLaw.integrable
  have lp (u : ℝ≥0) : MemLp (B u) 2 P := (h.hasLaw_eval u).hasGaussianLaw.memLp (by simp)
  have hc : ∫ ω, bridge B t ω ∂P = 0 := by
    unfold bridge
    rw [integral_sub (int _) ((int _).const_mul _), integral_const_mul,
      h.integral_eval, h.integral_eval, mul_zero, sub_zero]
  have hv : Var[bridge B t; P] = (t : ℝ) - (t : ℝ)^2 := by
    have ht : time t ≤ 1 := t.2.2
    rw [← covariance_self (gaussian_bridge h t).aemeasurable]
    calc
      _ = cov[bridge B t, B (time t); P] - (t : ℝ) * cov[bridge B t, B 1; P] := by
        conv_lhs => arg 2; change B (time t) - fun ω => (t : ℝ) * B 1 ω
        have hb : MemLp (bridge B t) 2 P := (gaussian_bridge h t).memLp (by simp)
        rw [covariance_sub_right hb (lp _) ((lp _).const_mul _),
          covariance_const_mul_right]
      _ = _ := by
        rw [endpoint_cov h, mul_zero, sub_zero]
        change cov[B (time t) - (fun ω => (t : ℝ) * B 1 ω), B (time t); P] = _
        rw [covariance_sub_left (lp _) ((lp _).const_mul _) (lp _),
          covariance_const_mul_left, h.covariance_eval, h.covariance_eval, min_self, min_eq_right ht]
        change (t : ℝ) - (t : ℝ) * (t : ℝ) = _
        ring
  rw [(gaussian_bridge h t).map_eq_gaussianReal, hc, hv]

private theorem density_bound [IsProbabilityMeasure P] (h : IsPreBrownianReal B P)
    (hmB : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)
    (σ z r : ℝ) (hr : 0 ≤ r) (t : unitInterval) :
    (∫⁻ ω, ENNReal.ofReal (density σ t (path B hc ω, z) ^ r) ∂P) ≤
      ENNReal.ofReal (Real.exp (r * |Real.log z| + (r * σ)^2 / 2)) := by
  let v : ℝ≥0 := ((t : ℝ) - (t : ℝ)^2).toNNReal
  let a := r * (t : ℝ) * Real.log z
  let c := r * σ
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp a * Real.exp (c * x))) := by
    fun_prop
  have hmap := bridge_map h t
  calc
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp a * Real.exp (c * x)) ∂gaussianReal 0 v := by
      rw [← hmap, lintegral_map hm (measurable_bridge hmB t)]
      · apply lintegral_congr
        intro ω
        simp only [density, path, ← Real.exp_mul, ← Real.exp_add, a, c]
        congr 2 <;> ring
    _ = ENNReal.ofReal (Real.exp (a + (v : ℝ) * c^2 / 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_exp_mul_gaussianReal c).const_mul (Real.exp a))
        (Filter.Eventually.of_forall fun x => show 0 ≤ Real.exp a * Real.exp (c * x) by positivity),
        integral_const_mul]
      have hmg := mgf_gaussianReal (X := id)
        (Measure.map_id : (gaussianReal 0 v).map id = gaussianReal 0 v) c
      change (∫ x, Real.exp (c * x) ∂gaussianReal 0 v) = _ at hmg
      rw [hmg, ← Real.exp_add, zero_mul, zero_add]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have ha : a ≤ r * |Real.log z| := by
        calc
          a ≤ (r * (t : ℝ)) * |Real.log z| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hr t.2.1)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (by simpa using mul_le_mul_of_nonneg_left t.2.2 hr) (abs_nonneg _)
      have hv : (v : ℝ) ≤ 1 := by
        change ((((t : ℝ) - (t : ℝ)^2).toNNReal : ℝ≥0) : ℝ) ≤ 1
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        rw [Real.coe_toNNReal _ (show 0 ≤ (t : ℝ) - (t : ℝ)^2 by
          nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)])]
        nlinarith [sq_nonneg (t : ℝ)]
      have hvc := mul_le_mul_of_nonneg_right hv (sq_nonneg c)
      dsimp [c] at hvc ⊢
      linarith

private def payoff (σ r : ℝ) (p : Path × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ t, density σ t p) ^ r)

private theorem measurable_payoff (σ r : ℝ) (hr : 0 ≤ r) : Measurable (payoff σ r) :=
  ENNReal.measurable_ofReal.comp
    ((Real.continuous_rpow_const hr).measurable.comp
      (measurable_density σ).stronglyMeasurable.integral_prod_left'.measurable)

private theorem formula_eq (hc : ∀ ω, Continuous fun t => B t ω) (σ β z : ℝ) :
    formula P B σ β z = ∫⁻ ω, payoff σ (1 / (1 - β)) (path B hc ω, z) ∂P := rfl

private theorem event_eq [IsProbabilityMeasure P] (h : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)
    (σ β : ℝ) (hr : 0 ≤ 1 / (1 - β)) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ ω in endpoint B σ ⁻¹' s, OMA.S_mo_363209.moment B σ β ω ∂P) =
    ∫⁻ z in s, formula P B σ β z ∂P.map (endpoint B σ) := by
  let X := path B hc
  let Y := endpoint B σ
  have hx : Measurable X := measurable_path hm hc
  have hy : Measurable Y := (measurable_const.mul (hm 1)).exp
  have hxy := (indep_path (P := P) h hm hc).comp measurable_id
    ((measurable_const.mul measurable_id).exp : Measurable fun u : ℝ => Real.exp (σ * u))
  have hlaw : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hxy.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  let F : Path × ℝ → ℝ≥0∞ := (Prod.snd ⁻¹' s).indicator (payoff σ (1 / (1 - β)))
  have hf : Measurable F := (measurable_payoff σ _ hr).indicator (hs.preimage measurable_snd)
  let : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hx.aemeasurable
  let : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hy.aemeasurable
  rw [← lintegral_indicator (hs.preimage hy), ← lintegral_indicator hs]
  calc
    _ = ∫⁻ ω, F (X ω, Y ω) ∂P := by
      apply lintegral_congr
      intro ω
      by_cases hw : Y ω ∈ s
      · have he : OMA.S_mo_363209.moment B σ β ω =
            payoff σ (1 / (1 - β)) (X ω, Y ω) := by
          unfold OMA.S_mo_363209.moment payoff
          congr 2
          apply integral_congr_ae
          filter_upwards with t
          simp only [density, X, path, bridge, Y, endpoint, Real.log_exp]
          congr 1
          ring
        simpa [F, hw] using he
      · simp [F, hw]
    _ = ∫⁻ p, F p ∂(P.map X).prod (P.map Y) := by
      rw [← hlaw, lintegral_map hf (hx.prodMk hy)]
    _ = _ := by
      rw [lintegral_prod_symm _ hf.aemeasurable]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ s
      · simpa [F, hz, formula_eq hc] using
          (lintegral_map (μ := P) ((measurable_payoff σ _ hr).comp
            (measurable_id.prodMk measurable_const)) hx)
      · simp [F, hz]

private theorem finite_formula [IsProbabilityMeasure P] (h : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)
    (σ β z : ℝ) (hr : 1 ≤ 1 / (1 - β)) : formula P B σ β z < ∞ := by
  let r := 1 / (1 - β)
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  let g (t : unitInterval) (ω : Ω) := density σ t (path B hc ω, z)
  have hgm : Measurable (Function.uncurry g) :=
    (measurable_density σ).comp
      (measurable_fst.prodMk (((measurable_path hm hc).comp measurable_snd).prodMk measurable_const))
  have hgr : Measurable (fun p : unitInterval × Ω => ENNReal.ofReal (g p.1 p.2 ^ r)) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_rpow_const hr0).measurable.comp hgm)
  rw [formula_eq hc]
  calc
    _ ≤ ∫⁻ ω, (∫⁻ t : unitInterval, ENNReal.ofReal (g t ω ^ r)) ∂P := by
      apply lintegral_mono
      intro ω
      have hf : Continuous (fun t => g t ω) := continuous_density σ _
      have hp : Continuous (fun t => g t ω ^ r) :=
        (Real.continuous_rpow_const hr0).comp hf
      have hi : Integrable (fun t => g t ω ^ r) volume :=
        hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hj := (convexOn_rpow hr).map_integral_le
        (Real.continuous_rpow_const hr0).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun t => le_of_lt (Real.exp_pos _))
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hi
      refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
      exact ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun t => Real.rpow_nonneg (Real.exp_pos _).le _)
    _ = ∫⁻ t : unitInterval, ∫⁻ ω, ENNReal.ofReal (g t ω ^ r) ∂P := by
      rw [← lintegral_prod_symm _ hgr.aemeasurable, lintegral_prod _ hgr.aemeasurable]
    _ ≤ ∫⁻ _ : unitInterval, ENNReal.ofReal (Real.exp (r * |Real.log z| + (r * σ)^2 / 2)) :=
      lintegral_mono (density_bound h hm hc σ z r hr0)
    _ < ∞ := by simp

private theorem measurable_formula [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)
    (σ β : ℝ) (hr : 0 ≤ 1 / (1 - β)) : Measurable (formula P B σ β) := by
  change Measurable (fun z => ∫⁻ ω, payoff σ (1 / (1 - β)) (path B hc ω, z) ∂P)
  exact ((measurable_payoff σ _ hr).comp
    (((measurable_path hm hc).comp measurable_fst).prodMk measurable_snd)).lintegral_prod_left'

end
end OMA.BridgeProof

open OMA.BridgeProof

theorem OMA.solution : type_of% @OMA.S_mo_363209.main := by
  intro Ω mΩ P hP B hB hm hc σ β hs hb hb'
  have hr : 1 ≤ 1 / (1 - β) := by
    apply (le_div_iff₀ (sub_pos.mpr hb')).2
    linarith
  have hr0 : 0 ≤ 1 / (1 - β) := le_trans zero_le_one hr
  exact ⟨fun z _ => finite_formula hB.toIsPreBrownianReal hm hc σ β z hr,
    measurable_formula (P := P) hm hc σ β hr0,
    event_eq hB.toIsPreBrownianReal hm hc σ β hr0⟩
