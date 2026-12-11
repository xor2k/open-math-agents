import OMAStatements.S_mo_374905

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace OMA.S_mo_374905.Sol

private noncomputable def linearMap : State →L[ℝ] State :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma linear_eq : linearFlux = linearMap := rfl

lemma linear_smooth : ContDiff ℝ ∞ linearFlux := by
  rw [linear_eq]
  exact linearMap.contDiff

lemma linear_hyperbolic (p : State) : StrictHyperbolic (fderiv ℝ linearFlux p) := by
  rw [linear_eq, ContinuousLinearMap.fderiv]
  refine ⟨0, 1, zero_lt_one, ⟨(1, 0), ?_, ?_⟩, ⟨(0, 1), ?_, ?_⟩⟩
  · simp
  · simp [linearMap]
  · simp
  · simp [linearMap]

private noncomputable def heat (t x : ℝ) : ℝ :=
  if 0 < t then Real.exp (-Real.log t / 2 - (x - 2) ^ 2 / (4 * t)) else 0

private lemma heat_time {t x : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heat s x)
      ((-1 / (2 * t) + (x - 2) ^ 2 / (4 * t ^ 2)) * heat t x) t := by
  have he : (fun s => heat s x) =ᶠ[𝓝 t]
      (fun s => Real.exp (-Real.log s / 2 - (x - 2) ^ 2 / (4 * s))) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [heat, hs]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have h : HasDerivAt (fun s => -Real.log s / 2 - (x - 2) ^ 2 / (4 * s))
      (-1 / (2 * t) + (x - 2) ^ 2 / (4 * t ^ 2)) t := by
    have hl := (Real.hasDerivAt_log ht.ne').neg.div_const 2
    have hi := ((hasDerivAt_id' t).const_mul 4).inv (by simpa using ht.ne')
    convert! hl.sub (hi.const_mul ((x - 2) ^ 2)) using 1 <;>
      field_simp [ht.ne'] <;> ring
  simpa [heat, ht, mul_comm] using h.exp

private lemma heat_space {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => heat t y) (-(x - 2) / (2 * t) * heat t x) x := by
  have h : HasDerivAt (fun y => -Real.log t / 2 - (y - 2) ^ 2 / (4 * t))
      (-(x - 2) / (2 * t)) x := by
    have hy := ((hasDerivAt_id' x).sub_const 2).pow 2
    convert! (hasDerivAt_const x (-Real.log t / 2)).sub (hy.div_const (4 * t))
      using 1 <;> field_simp [ht.ne'] <;> ring
  simpa [heat, ht, mul_comm] using h.exp

private lemma heat_space_space {t x : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv fun y => heat t y)
      ((-1 / (2 * t) + (x - 2) ^ 2 / (4 * t ^ 2)) * heat t x) x := by
  have he : (deriv fun y => heat t y) = fun y => -(y - 2) / (2 * t) * heat t y :=
    funext fun y => (heat_space ht y).deriv
  rw [he]
  have hl : HasDerivAt (fun y => -(y - 2) / (2 * t)) (-1 / (2 * t)) x :=
    (((hasDerivAt_id' x).sub_const 2).neg).div_const (2 * t)
  convert! hl.mul (heat_space ht x) using 1 <;> field_simp [ht.ne'] <;> ring

private lemma heat_trace {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun t => heat t x) (𝓝[>] 0) (𝓝 0) := by
  have hx2 : 1 ≤ (x - 2) ^ 2 := by
    have h := hx.2
    nlinarith [sq_nonneg (x - 1)]
  have he : Tendsto (fun t : ℝ => (t⁻¹) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 4) * t⁻¹))
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (1 / 4)
      (by norm_num)).comp tendsto_inv_nhdsGT_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [heat, ht, Real.exp_nonneg]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [heat, if_pos ht, Real.rpow_def_of_pos (inv_pos.mpr ht), ← Real.exp_add, Real.log_inv]
    apply Real.exp_le_exp.mpr
    have hb := div_le_div_of_nonneg_right hx2 (show 0 ≤ 4 * t by positivity)
    have h : (-(1 / 4) : ℝ) * t⁻¹ = -(1 / (4 * t)) := by ring
    rw [h]
    linarith

lemma interval_nonunique :
    ∃ U V : ℝ → ℝ → State, IntervalSolution U ∧ IntervalSolution V ∧ U 1 0 ≠ V 1 0 := by
  refine ⟨fun _ _ => 0, fun t x => (heat t x, 0), ?_, ?_, ?_⟩
  · exact ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
      fun _ _ => ⟨rfl, tendsto_const_nhds⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t x ht _
      exact ⟨(heat_time ht).deriv.trans (heat_space_space ht).deriv.symm, by simp⟩
    · intro t x ht _
      exact ⟨(heat_time ht).differentiableAt, differentiableAt_const _,
        (heat_space_space ht).differentiableAt, by simp,
        (heat_space ht x).differentiableAt, differentiableAt_const _⟩
    · intro x hx
      refine ⟨by simp [heat], ?_⟩
      change Tendsto _ _ (𝓝 ((0 : ℝ), (0 : ℝ)))
      rw [nhds_prod_eq]
      exact (heat_trace hx).prodMk tendsto_const_nhds
  · intro h
    have h0 : heat 1 0 = 0 := (congrArg Prod.fst h).symm
    unfold heat at h0
    rw [if_pos zero_lt_one] at h0
    exact Real.exp_ne_zero _ h0

lemma flux_smooth : ContDiff ℝ ∞ flux := by
  unfold flux
  exact ((((contDiff_fst.pow 3).div_const 3).add
    (contDiff_fst.mul (contDiff_snd.pow 2))).add contDiff_snd).prodMk contDiff_const

private noncomputable def fluxMap (p : State) : State →L[ℝ] State :=
  ContinuousLinearMap.prod
    ((p.1 ^ 2 + p.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * p.1 * p.2 + 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0

private lemma flux_deriv (p : State) : fderiv ℝ flux p = fluxMap p := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have hg := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have h := ((((hf.pow 3).mul_const (1 / 3 : ℝ)).add (hf.mul (hg.pow 2))).add hg).prodMk
    (hasFDerivAt_const (0 : ℝ) p)
  have he : flux = fun q : State => (q.1 ^ 3 * (1 / 3) + q.1 * q.2 ^ 2 + q.2, 0) := by
    funext q
    apply Prod.ext
    · simp [flux]; ring
    · rfl
  have h' := h.fderiv
  simp only [Pi.add_apply, Pi.mul_apply] at h'
  rw [he, h']
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · simp [fluxMap, smul_eq_mul] <;> ring
  · simp [fluxMap]

private lemma fluxMap_apply (p v : State) :
    fluxMap p v = ((p.1 ^ 2 + p.2 ^ 2) * v.1 + (2 * p.1 * p.2 + 1) * v.2, 0) := rfl

lemma flux_hyperbolic (p : State) : StrictHyperbolic (fderiv ℝ flux p) ↔ p ≠ 0 := by
  rw [flux_deriv]
  constructor
  · rintro ⟨a, b, hab, ⟨v, hv, hav⟩, ⟨w, hw, hbw⟩⟩ rfl
    have hz (c : ℝ) (u : State) (hc : c ≠ 0) (hu : fluxMap 0 u = c • u) :
        u = 0 := by
      have h₂ : c * u.2 = 0 := by
        simpa [fluxMap_apply, smul_eq_mul, eq_comm] using congrArg Prod.snd hu
      have h₂' := (mul_eq_zero.mp h₂).resolve_left hc
      have h₁ : c * u.1 = 0 := by
        simpa [fluxMap_apply, smul_eq_mul, h₂', eq_comm] using congrArg Prod.fst hu
      exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left hc) h₂'
    by_cases ha : a = 0
    · exact hw (hz b w (by linarith) hbw)
    · exact hv (hz a v ha hav)
  · intro hp
    have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      rcases not_and_or.mp (show ¬ (p.1 = 0 ∧ p.2 = 0) from
        fun h => hp (Prod.ext h.1 h.2)) with h | h
      · linarith [sq_pos_of_ne_zero h, sq_nonneg p.2]
      · linarith [sq_pos_of_ne_zero h, sq_nonneg p.1]
    refine ⟨0, p.1 ^ 2 + p.2 ^ 2, hpos,
      ⟨(-(2 * p.1 * p.2 + 1), p.1 ^ 2 + p.2 ^ 2), ?_, ?_⟩, ⟨(1, 0), by simp, ?_⟩⟩
    · intro h
      exact hpos.ne' (congrArg Prod.snd h)
    · rw [fluxMap_apply, zero_smul]
      apply Prod.ext <;> simp <;> ring
    · rw [fluxMap_apply]
      apply Prod.ext <;> simp [smul_eq_mul]

private noncomputable def step (d a x : ℝ) : ℝ := if a < x then d else 0

private lemma step_mono {d : ℝ} (hd : 0 ≤ d) (a : ℝ) : Monotone (step d a) := by
  intro x y hxy
  by_cases hx : a < x
  · simp [step, hx, hx.trans_le hxy]
  · by_cases hy : a < y <;> simp [step, hx, hy, hd]

private lemma step_bounds {d : ℝ} (hd : 0 ≤ d) (a x : ℝ) :
    0 ≤ step d a x ∧ step d a x ≤ d := by
  unfold step
  split_ifs <;> simp [hd]

private lemma initial_step (d x : ℝ) :
    (initial d x).2 = step d (-1) x - step d 1 x := by
  by_cases h₁ : (-1 : ℝ) < x <;> by_cases h₂ : (1 : ℝ) < x
  · simp [initial, step, h₁, h₂, not_le.mpr h₂]
  · simp [initial, step, h₁, h₂, le_of_not_gt h₂]
  · exact False.elim (h₁ (lt_trans (by norm_num) h₂))
  · simp [initial, step, h₁, h₂]

lemma initial_bounds {d : ℝ} (hd : 0 < d) :
    tsupport (initial d) = Icc (-1 : ℝ) 1 ∧
      eVariationOn (initial d) univ ≤ ENNReal.ofReal (2 * d) := by
  constructor
  · have hs : Function.support (initial d) = Ioc (-1 : ℝ) 1 := by
      ext x
      by_cases hx : x ∈ Ioc (-1 : ℝ) 1 <;> simp [initial, hx, hd.ne', Function.mem_support]
    rw [tsupport, hs, closure_Ioc (by norm_num)]
  · let G : ℝ → ℝ := fun x => step d (-1) x + step d 1 x
    have hG : Monotone G := (step_mono hd.le (-1)).add (step_mono hd.le 1)
    have hdist {x y : ℝ} (hxy : x ≤ y) :
        edist (initial d y) (initial d x) ≤ ENNReal.ofReal (G y - G x) := by
      rw [Prod.edist_eq]
      change max (edist (0 : ℝ) 0) _ ≤ _
      rw [edist_self, max_eq_right zero_le, edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      rw [initial_step, initial_step]
      have h₁ := step_mono hd.le (-1) hxy
      have h₂ := step_mono hd.le 1 hxy
      calc
        |step d (-1) y - step d 1 y - (step d (-1) x - step d 1 x)| =
            |(step d (-1) y - step d (-1) x) - (step d 1 y - step d 1 x)| := by
          congr 1
          ring
        _ ≤ |step d (-1) y - step d (-1) x| + |step d 1 y - step d 1 x| := by
          simpa only [← sub_eq_add_neg, abs_neg] using
            (abs_add_le (step d (-1) y - step d (-1) x) (-(step d 1 y - step d 1 x)))
        _ = G y - G x := by
          rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂)]
          dsimp [G]
          ring
    refine iSup_le ?_
    rintro ⟨n, u, hu, _⟩
    have hn (i : ℕ) : 0 ≤ G (u (i + 1)) - G (u i) :=
      sub_nonneg.mpr (hG (hu (Nat.le_succ i)))
    calc
      _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (G (u (i + 1)) - G (u i)) :=
        Finset.sum_le_sum fun i _ => hdist (hu (Nat.le_succ i))
      _ = ENNReal.ofReal (G (u n) - G (u 0)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
        exact congrArg ENNReal.ofReal (Finset.sum_range_sub (fun i => G (u i)) n)
      _ ≤ ENNReal.ofReal (2 * d) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [G]
        linarith [(step_bounds hd.le (-1) (u n)).2, (step_bounds hd.le 1 (u n)).2,
          (step_bounds hd.le (-1) (u 0)).1, (step_bounds hd.le 1 (u 0)).1]

private lemma value_bound {f : ℝ → State} {M : ℝ} (hM : 0 ≤ M)
    (hi : Integrable f) (hv : eVariationOn f univ ≤ ENNReal.ofReal M) (x : ℝ) :
    |(f x).1| ≤ M ∧ |(f x).2| ≤ M := by
  have hd (y : ℝ) : |(f x).1 - (f y).1| ≤ M ∧ |(f x).2 - (f y).2| ≤ M := by
    have he := (eVariationOn.edist_le f (mem_univ x) (mem_univ y)).trans hv
    simpa only [edist_dist, ENNReal.ofReal_le_ofReal_iff hM, Prod.dist_eq, max_le_iff, Real.dist_eq]
      using he
  have h (g : ℝ → ℝ) (hg : Integrable g) (hgd : ∀ y, |g x - g y| ≤ M) :
      |g x| ≤ M := by
    by_contra! hgt
    let a := |g x| - M
    have ha : 0 < a := sub_pos.mpr hgt
    have hi' : Integrable (fun _ : ℝ => a) := by
      refine hg.norm.mono' aestronglyMeasurable_const (ae_of_all _ fun y => ?_)
      change ‖a‖ ≤ ‖g y‖
      simp only [Real.norm_eq_abs, abs_of_pos ha]
      dsimp only [a]
      linarith [hgd y, abs_sub_abs_le_abs_sub (g x) (g y)]
    rcases integrable_const_iff.mp hi' with h0 | hfin
    · exact ha.ne' h0
    · have htop : (volume : Measure ℝ) univ < ⊤ := hfin.measure_univ_lt_top
      simp at htop
  exact ⟨h _ hi.fst fun y => (hd y).1, h _ hi.snd fun y => (hd y).2⟩

private lemma pairing_bound {f ψ : ℝ → ℝ} {M : ℝ} (hf : Measurable f)
    (hψ : Measurable ψ) (hi : Integrable (fun x => |ψ x|))
    (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun x => f x * ψ x) ∧ |pairing f ψ| ≤ M * ∫ x, |ψ x| := by
  have hb (x : ℝ) : |f x * ψ x| ≤ M * |ψ x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  have hc := hi.const_mul M
  have hp : Integrable (fun x => f x * ψ x) := by
    refine hc.mono' (hf.mul hψ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs] using hb x
  refine ⟨hp, ?_⟩
  unfold pairing
  calc
    |∫ x, f x * ψ x| ≤ ∫ x, |f x * ψ x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |ψ x| := integral_mono hp.abs hc hb
    _ = _ := integral_const_mul _ _

private lemma nonlinear_bound {u v K : ℝ} (hu : |u| ≤ K) (hv : |v| ≤ K) :
    |u ^ 3 / 3 + u * v ^ 2| ≤ 2 * K ^ 3 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hu
  calc
    |u ^ 3 / 3 + u * v ^ 2| ≤ |u ^ 3 / 3| + |u * v ^ 2| := abs_add_le _ _
    _ = |u| ^ 3 / 3 + |u| * |v| ^ 2 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_pow]
    _ ≤ K ^ 3 / 3 + K * K ^ 2 := by gcongr
    _ ≤ 2 * K ^ 3 := by nlinarith [show 0 ≤ K ^ 3 by positivity]

lemma obstruction :
    ∀ C ε : ℝ, 0 < C → 0 < ε →
      ∃ d ∈ Ioo (0 : ℝ) ε, ¬ ∃ U : ℝ → ℝ → State, WeakSolution d U ∧
        ∀ t ∈ Icc (0 : ℝ) 1, Integrable (U t) ∧
          eVariationOn (U t) univ ≤ ENNReal.ofReal (C * (2 * d)) := by
  intro C ε hC hε
  let δ : ℝ := min (1 / 2) (1 / (8 * C))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 / 2 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / (8 * C) := min_le_right _ _
  let b : ContDiffBump (1 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let φ : ℝ → ℝ := b
  have hc : ContDiff ℝ ∞ φ := b.contDiff
  have hs : HasCompactSupport φ := b.hasCompactSupport
  have hdc : ContDiff ℝ ∞ (deriv φ) := hc.deriv'
  have hds : HasCompactSupport (deriv φ) := hs.deriv
  have hφi : Integrable (fun x => |φ x|) :=
    hc.continuous.abs.integrable_of_hasCompactSupport hs.norm
  have hdi : Integrable (fun x => |deriv φ x|) :=
    hdc.continuous.abs.integrable_of_hasCompactSupport hds.norm
  have hone : φ 1 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ).le)
  have hneg : φ (-1) = 0 := by
    apply b.zero_of_le_dist
    change δ ≤ dist (-1 : ℝ) 1
    rw [Real.dist_eq]
    norm_num
    linarith
  have hφsmall : ∫ x, |φ x| ≤ 2 * δ := by
    have hz (x : ℝ) (hx : x ∉ Icc (1 - δ) (1 + δ)) : |φ x| = 0 := by
      have hb : δ ≤ dist x 1 := by
        rw [Real.dist_eq]
        by_contra! h
        rw [abs_lt] at h
        exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
      change |b x| = 0
      rw [b.zero_of_le_dist hb, abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc
      _ ≤ ∫ _ in Icc (1 - δ) (1 + δ), (1 : ℝ) := by
        refine setIntegral_mono_on hφi.integrableOn (integrableOn_const (by simp))
          measurableSet_Icc ?_
        intro x _
        exact (abs_of_nonneg (b.nonneg (x := x))).trans_le b.le_one
      _ = 2 * δ := by
        simp [Real.volume_real_Icc_of_le (by linarith : 1 - δ ≤ 1 + δ)]
        ring
  let A : ℝ := ∫ x, |deriv φ x|
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  let P : ℝ := (2 * C) ^ 3
  have hP : 0 < P := by dsimp [P]; positivity
  let R : ℝ := 8 * P * (A + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  let d : ℝ := min (ε / 2) (min 1 (1 / R))
  have hd : 0 < d := lt_min (half_pos hε) (lt_min zero_lt_one (by positivity))
  have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hd₁ : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ 1 / R := (min_le_right _ _).trans (min_le_right _ _)
  have hdR : R * d ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hR).mp hd₂
  let K : ℝ := 2 * C * d
  let B : ℝ := 2 * K ^ 3
  have hBA : B * A ≤ d / 4 := by
    have hdd : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
    have hAd : A * d ^ 2 ≤ (A + 1) * d :=
      (mul_le_mul_of_nonneg_left hdd hA).trans
        (mul_le_mul_of_nonneg_right (by linarith) hd.le)
    have hq : 2 * P * (A + 1) * d ≤ 1 / 4 := by
      dsimp [R] at hdR
      linarith
    calc
      B * A = (2 * P * (A * d ^ 2)) * d := by dsimp [B, K, P]; ring
      _ ≤ (2 * P * ((A + 1) * d)) * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAd (by positivity)) hd.le
      _ = (2 * P * (A + 1) * d) * d := by ring
      _ ≤ d / 4 := by
        linarith only [mul_le_mul_of_nonneg_right hq hd.le]
  refine ⟨d, ⟨hd, hdε⟩, ?_⟩
  rintro ⟨U, ⟨hm, he⟩, hv⟩
  have hU (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      |(U s x).1| ≤ K ∧ |(U s x).2| ≤ K := by
    have hK : K = C * (2 * d) := by dsimp [K]; ring
    rw [hK]
    exact value_bound (by positivity) (hv s hs).1 (hv s hs).2 x
  have hmU (s : ℝ) : Measurable (U s) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hL : |pairing (fun x => (U 1 x).1) φ| ≤ d / 2 := by
    have hb := (pairing_bound (hmU 1).fst hc.continuous.measurable hφi
      (fun x => (hU 1 h1 x).1)).2
    have hδC : δ * (8 * C) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ₂
    calc
      _ ≤ K * ∫ x, |φ x| := hb
      _ ≤ K * (2 * δ) := mul_le_mul_of_nonneg_left hφsmall (by dsimp [K]; positivity)
      _ ≤ d / 2 := by
        dsimp [K]
        nlinarith only [mul_le_mul_of_nonneg_right hδC hd.le]
  have hInit : pairing (fun x => (initial d x).2) (deriv φ) = d := by
    have H (x : ℝ) : (initial d x).2 * deriv φ x =
        (Ioc (-1 : ℝ) 1).indicator (fun x => d * deriv φ x) x := by
      by_cases hx : x ∈ Ioc (-1 : ℝ) 1 <;> simp [initial, hx]
    simp only [pairing, H]
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ => hc.differentiable (by simp) x) (hdc.continuous.intervalIntegrable _ _),
      hone, hneg]
    ring
  let F : ℝ → ℝ := fun s => pairing (fun x => (flux (U s x)).1) (deriv φ)
  have hF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |F s - d| ≤ B * A := by
    let N : ℝ → ℝ := fun x => (U s x).1 ^ 3 / 3 + (U s x).1 * (U s x).2 ^ 2
    have hN : Measurable N := by
      dsimp [N]
      fun_prop
    have hn := pairing_bound hN hdc.continuous.measurable hdi
      (fun x => nonlinear_bound (hU s hs x).1 (hU s hs x).2)
    have hl := pairing_bound (hmU s).snd hdc.continuous.measurable hdi
      (fun x => (hU s hs x).2)
    have hsplit : F s = pairing N (deriv φ) + pairing (fun x => (U s x).2) (deriv φ) := by
      unfold F pairing
      rw [← integral_add hn.1 hl.1]
      apply integral_congr_ae
      exact ae_of_all _ fun x => add_mul (N x) (U s x).2 (deriv φ x)
    rw [hsplit, (he s hs (deriv φ) hdc hds).2, hInit, add_sub_cancel_right]
    exact hn.2
  have hFi : IntervalIntegrable F volume 0 1 := by
    have hJ : Measurable (fun z : ℝ × ℝ => (flux (U z.1 z.2)).1 * deriv φ z.2) :=
      (flux_smooth.continuous.measurable.comp hm).fst.mul
        (hdc.continuous.measurable.comp measurable_snd)
    have hFm : StronglyMeasurable F := hJ.stronglyMeasurable.integral_prod_right'
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hi : Integrable (fun _ : ℝ => B * A + d) (volume.restrict (Ioc 0 1)) :=
      integrableOn_const (by simp)
    refine hi.mono' hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with s hst
    rw [Real.norm_eq_abs]
    calc
      |F s| = |(F s - d) + d| := by rw [sub_add_cancel]
      _ ≤ |F s - d| + |d| := abs_add_le _ _
      _ ≤ B * A + d := add_le_add (hF s (Ioc_subset_Icc_self hst)) (abs_of_pos hd).le
  have hLower : d - B * A ≤ pairing (fun x => (U 1 x).1) φ := by
    rw [(he 1 h1 φ hc hs).1]
    have hb : ∀ s ∈ Icc (0 : ℝ) 1, d - B * A ≤ F s := by
      intro s hs
      linarith [(abs_le.mp (hF s hs)).1]
    have ht := intervalIntegral.integral_mono_on zero_le_one
      (f := fun _ => d - B * A) (g := F) intervalIntegrable_const hFi hb
    simpa [F] using ht
  linarith [le_of_abs_le hL]

end OMA.S_mo_374905.Sol

theorem OMA.solution : type_of% @OMA.S_mo_374905.main :=
  ⟨⟨OMA.S_mo_374905.Sol.linear_smooth,
    OMA.S_mo_374905.Sol.linear_hyperbolic,
    OMA.S_mo_374905.Sol.interval_nonunique⟩,
   ⟨OMA.S_mo_374905.Sol.flux_smooth,
    OMA.S_mo_374905.Sol.flux_hyperbolic,
    fun _ hd => OMA.S_mo_374905.Sol.initial_bounds hd,
    OMA.S_mo_374905.Sol.obstruction⟩⟩
