import OMAStatements.S_mo_86873

open Filter Set OMA.S_mo_86873
open scoped NNReal Topology ZeroAtInfty ContDiff

namespace OMA.S_mo_86873

private def translation (t : ℝ≥0) (x : ℝ) : ℝ := x + t

private lemma translation_feller : IsFellerFlow translation := by
  constructor
  · constructor
    · intro x
      simp [translation]
    · intro s t x
      simp [translation, add_assoc]
  · intro f
    let orbit (t : ℝ≥0) := f.comp (Homeomorph.addRight (t : ℝ)).toCocompactMap
    refine ⟨orbit, ?_, fun _ _ => rfl⟩
    rw [continuous_iff_continuousAt]
    intro t
    apply ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ :=
      Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous f) ε hε
    have htime := (NNReal.continuous_coe.continuousAt (x := t)).tendsto
    filter_upwards [htime.eventually (Metric.ball_mem_nhds (t : ℝ) hδ)] with u hu x
    change dist (f (x + (t : ℝ))) (f (x + (u : ℝ))) < ε
    apply h
    rw [dist_add_left, dist_comm]
    exact Metric.mem_ball.mp hu

-- The integrated rate along the translation is exp(x + s) - exp(x).
private noncomputable def changed (t : ℝ≥0) (x : ℝ) : ℝ :=
  Real.log (Real.exp x + t)

private noncomputable def clock (p : ℝ × ℝ) : ℝ :=
  Real.log (Real.exp p.2 + p.1) - p.2

private lemma exp_add_time_pos (t : ℝ≥0) (x : ℝ) : 0 < Real.exp x + (t : ℝ) :=
  add_pos_of_pos_of_nonneg (Real.exp_pos x) t.property

private lemma clock_smooth : ContDiffOn ℝ ∞ clock (Ici 0 ×ˢ univ) := by
  intro p hp
  have hp₀ : 0 ≤ p.1 := hp.1
  have hpos : 0 < Real.exp p.2 + p.1 :=
    add_pos_of_pos_of_nonneg (Real.exp_pos p.2) hp₀
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.exp q.2 + q.1) p :=
    ((Real.contDiff_exp.comp contDiff_snd).add contDiff_fst).contDiffAt
  exact ((h.log hpos.ne').sub contDiff_snd.contDiffAt).contDiffWithinAt

private lemma clock_zero (x : ℝ) : clock (0, x) = 0 := by
  simp [clock]

private lemma clock_strictMono (x : ℝ) :
    StrictMono (fun t : ℝ≥0 => clock (t, x)) := by
  intro s t hst
  exact sub_lt_sub_right
    (Real.strictMonoOn_log (exp_add_time_pos s x) (exp_add_time_pos t x)
      (add_lt_add_right (NNReal.coe_lt_coe.mpr hst) _)) _

private lemma clock_unbounded (x : ℝ) :
    Tendsto (fun t : ℝ≥0 => clock (t, x)) atTop atTop := by
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop (Real.exp x) hcoe)
  simpa only [clock, sub_eq_add_neg, Function.comp_def] using
    tendsto_atTop_add_const_right atTop (-x) hlog

private lemma changed_flow : IsFlow changed := by
  constructor
  · intro x
    simp [changed]
  · intro s t x
    simp only [changed, NNReal.coe_add, Real.exp_log (exp_add_time_pos s x), add_assoc]

private lemma changed_continuous (t : ℝ≥0) : Continuous (changed t) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Continuous (fun y : ℝ => Real.exp y + (t : ℝ)) :=
    Real.continuous_exp.add continuous_const
  exact (Real.continuousAt_log (exp_add_time_pos t x).ne').comp (x := x) h.continuousAt

-- adapted from `schwartz_tendsto_atBot` in mo-201997.lean
private lemma tendsto_zero_atBot (f : C₀(ℝ, ℝ)) : Tendsto f atBot (𝓝 0) := by
  have hf := zero_at_infty f
  rw [cocompact_eq_atBot_atTop] at hf
  exact hf.mono_left le_sup_left

private lemma changed_not_feller : ¬ IsFellerFlow changed := by
  let bump (x : ℝ) := max (1 - |x|) 0
  let f : C₀(ℝ, ℝ) :=
    { toFun := bump
      continuous_toFun := (continuous_const.sub continuous_abs).max continuous_const
      zero_at_infty' := by
        apply HasCompactSupport.is_zero_at_infty
        refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
        intro x hx
        have h : 1 ≤ |x| := le_of_not_gt fun h => hx (abs_le.mp h.le)
        exact max_eq_right (sub_nonpos.mpr h) }
  have hf₀ : f 0 = 1 := by
    change bump 0 = 1
    norm_num [bump]
  have harg : Tendsto (fun x => Real.exp x + 1) atBot (𝓝 1) := by
    simpa using Real.tendsto_exp_atBot.add_const 1
  have hlimit : Tendsto (changed 1) atBot (𝓝 0) := by
    change Tendsto (fun x : ℝ => Real.log (Real.exp x + ((1 : ℝ≥0) : ℝ))) atBot (𝓝 0)
    simpa only [NNReal.coe_one, Real.log_one, Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp harg
  intro hF
  obtain ⟨orbit, _, h_orbit⟩ := hF.2 f
  have hzero : Tendsto (fun x => f (changed 1 x)) atBot (𝓝 0) :=
    (tendsto_zero_atBot (orbit 1)).congr (h_orbit 1)
  have hvalue : Tendsto (fun x => f (changed 1 x)) atBot (𝓝 1) := by
    rw [← hf₀]
    exact (f.continuous.tendsto 0).comp hlimit
  exact zero_ne_one (tendsto_nhds_unique hzero hvalue)

end OMA.S_mo_86873

theorem OMA.solution : type_of% @OMA.S_mo_86873.main := by
  refine ⟨translation, clock, translation_feller, clock_smooth,
    fun x => ⟨clock_zero x, clock_strictMono x, clock_unbounded x⟩,
    changed, ?_, changed_flow, changed_continuous, changed_not_feller⟩
  intro t x
  have h : 0 ≤ clock (t, x) := by
    have hmono := (clock_strictMono x).monotone (show (0 : ℝ≥0) ≤ t from bot_le)
    simpa [clock_zero] using hmono
  refine ⟨⟨clock (t, x), h⟩, rfl, ?_⟩
  change changed t x = x + clock (t, x)
  simp [changed, clock]
