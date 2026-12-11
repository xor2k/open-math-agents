import OMAStatements.S_mo_390230

noncomputable section

open MeasureTheory Set Filter Topology
open OMA.S_mo_390230

namespace OMA.SignedRiesz

variable {n : ℕ}

private theorem measurableInteraction {f h : Point n → ℝ} {k : ℝ → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hk : Measurable k) :
    Measurable (interaction f h k) :=
  ((hf.comp measurable_fst).mul (hh.comp measurable_snd)).mul
    (hk.comp ((measurable_fst.sub measurable_snd).norm))

private theorem mass {f F : Point n → ℝ} (hf : Rearrangement f F) :
    (∫⁻ x, ENNReal.ofReal (f x)) = ∫⁻ x, ENNReal.ofReal (F x) := by
  rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hf.2.2.1) hf.1.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hf.2.2.2.1) hf.2.1.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  exact hf.2.2.2.2.2 t ht

private theorem massIntegrable {f F : Point n → ℝ} (hf : Rearrangement f F)
    (hi : Integrable F) : Integrable f := by
  refine ⟨hf.1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf.2.2.1)).2 ?_⟩
  rw [mass hf]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf.2.2.2.1)).1 hi.2

private theorem massIntegral {f F : Point n → ℝ} (hf : Rearrangement f F) :
    (∫ x, f x) = ∫ x, F x := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf.2.2.1) hf.1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf.2.2.2.1) hf.2.1.aestronglyMeasurable,
    mass hf]

private theorem rearrangedNonzero {f F : Point n → ℝ} (hf : Rearrangement f F)
    (hn : ¬ (f =ᵐ[volume] 0)) : ¬ (F =ᵐ[volume] 0) := by
  intro he
  apply hn
  have H : (∫⁻ x, ENNReal.ofReal (f x)) = 0 := by
    rw [mass hf, lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [he] with x hx
    change F x = 0 at hx
    simp [hx]
  have ha := (lintegral_eq_zero_iff hf.1.ennreal_ofReal).1 H
  filter_upwards [ha] with x hx
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hf.2.2.1 x)

private theorem aeNormNe [Nontrivial (Point n)] (r : ℝ) :
    ∀ᵐ x : Point n ∂volume, ‖x‖ ≠ r := by
  rw [ae_iff]
  simpa only [not_not, ← dist_zero_right, ← Metric.mem_sphere, Set.ofPred_mem_eq] using
    (Measure.addHaar_sphere (volume : Measure (Point n)) 0 r)

private theorem aeOffDiagonal [Nontrivial (Point n)] :
    ∀ᵐ z : Point n × Point n ∂volume, 0 < ‖z.1 - z.2‖ := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).norm)).2
  refine ae_of_all _ fun x => ?_
  change ∀ᵐ y : Point n ∂volume, 0 < ‖x - y‖
  simpa only [norm_pos_iff, sub_ne_zero, ne_comm (a := x), ae_iff, not_not,
    Set.ofPred_eq_eq_singleton] using
    (measure_singleton x : volume ({x} : Set (Point n)) = 0)

private theorem sliceOn {f h : Point n → ℝ} {g : ℝ → ℝ} {y : Point n}
    {s : Set (Point n)} {c : ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hy : 0 < h y) (hs : MeasurableSet s) (hc : 0 < c)
    (hi : Integrable (fun x => interaction f h g (x, y)))
    (hb : ∀ x ∈ s, c ≤ |g ‖x - y‖|) : IntegrableOn f s := by
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (mul_pos (b := c) hy hc).ne') f).mp
  refine hi.integrableOn.norm.mono' (by exact (measurable_const.mul hf).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
  simp only [interaction, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x),
    abs_of_pos hy, abs_of_pos hc]
  calc
    h y * c * f x = f x * h y * c := by ring
    _ ≤ f x * h y * |g ‖x - y‖| :=
      mul_le_mul_of_nonneg_left (hb x hx) (mul_nonneg (hf0 x) hy.le)

private theorem radialIntegrable [Nontrivial (Point n)]
    {f h : Point n → ℝ} {g : ℝ → ℝ} {R : ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hrad : ∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    (hh0 : ∀ x, 0 ≤ h x) (hhn : ¬ (h =ᵐ[volume] 0))
    (hg : StrictAntiOn g (Ioi 0)) (hR : 0 < R) (hgR : g R < 0)
    (hi : Integrable (interaction f h g)) : Integrable f := by
  have hp : ∃ᶠ y : Point n in ae volume, 0 < h y := by
    intro hn
    apply hhn
    filter_upwards [hn] with y hy
    exact le_antisymm (le_of_not_gt hy) (hh0 y)
  have hs : ∀ᵐ y ∂volume, Integrable (fun x => interaction f h g (x, y)) :=
    hi.prod_left_ae
  obtain ⟨u, hu, hsu, hu0⟩ := ((hp.and_eventually (hs.and (aeNormNe 0))).exists)
  obtain ⟨v, hv, hsv, hv0, hvu⟩ :=
    ((hp.and_eventually (hs.and ((aeNormNe 0).and (aeNormNe ‖u‖)))).exists)
  have hnear : ∃ δ > 0, IntegrableOn f {x | ‖x‖ < δ} := by
    suffices aux : ∀ a b : Point n, 0 < h a → 0 < h b →
        Integrable (fun x => interaction f h g (x, a)) →
        Integrable (fun x => interaction f h g (x, b)) →
        0 < ‖a‖ → ‖a‖ < ‖b‖ → ∃ δ > 0, IntegrableOn f {x | ‖x‖ < δ} by
      rcases lt_or_gt_of_ne hvu with hlt | hlt
      · exact aux v u hv hu hsv hsu (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)) hlt
      · exact aux u v hu hv hsu hsv (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)) hlt
    intro a b ha hb hsa hsb ha0 hab
    let q := (‖a‖ + ‖b‖) / 2
    have haq : ‖a‖ < q := by dsimp [q]; linarith
    have hqb : q < ‖b‖ := by dsimp [q]; linarith
    by_cases hq : 0 < g q
    · let δ := min ‖a‖ (q - ‖a‖)
      refine ⟨δ, lt_min ha0 (sub_pos.mpr haq),
        sliceOn hf hf0 ha (measurableSet_lt measurable_norm measurable_const) hq hsa ?_⟩
      intro x hx
      change ‖x‖ < δ at hx
      have h₁ := (lt_min_iff.mp hx).1
      have h₂ := (lt_min_iff.mp hx).2
      have hpos : 0 < ‖x - a‖ := by
        have hn := norm_sub_norm_le a x
        rw [norm_sub_rev a x] at hn
        linarith
      have hh := hg.antitoneOn (show ‖x - a‖ ∈ Ioi 0 from hpos)
        (show q ∈ Ioi 0 from ha0.trans haq) (by linarith [norm_sub_le x a])
      exact hh.trans (le_abs_self _)
    · let p := (q + ‖b‖) / 2
      have hqp : q < p := by dsimp [p]; linarith
      have hpb : p < ‖b‖ := by dsimp [p]; linarith
      have hpg : g p < 0 :=
        (hg (ha0.trans haq) ((ha0.trans haq).trans hqp) hqp).trans_le (le_of_not_gt hq)
      refine ⟨‖b‖ - p, sub_pos.mpr hpb,
        sliceOn hf hf0 hb (measurableSet_lt measurable_norm measurable_const)
          (neg_pos.mpr hpg) hsb ?_⟩
      intro x hx
      change ‖x‖ < ‖b‖ - p at hx
      have hn := norm_sub_norm_le b x
      rw [norm_sub_rev b x] at hn
      have hle : p ≤ ‖x - b‖ := by linarith
      have hp0 := ((ha0.trans haq).trans hqp)
      exact (neg_le_neg (hg.antitoneOn hp0 (hp0.trans_le hle) hle)).trans (neg_le_abs _)
  obtain ⟨δ, hδ, hsmall⟩ := hnear
  have htail : IntegrableOn f {x | R + ‖u‖ ≤ ‖x‖} := by
    refine sliceOn hf hf0 hu (measurableSet_le measurable_const measurable_norm)
      (neg_pos.mpr hgR) hsu ?_
    intro x hx
    change R + ‖u‖ ≤ ‖x‖ at hx
    have hrx : R ≤ ‖x - u‖ := by linarith [norm_sub_norm_le x u]
    exact (neg_le_neg (hg.antitoneOn hR (hR.trans_le hrx) hrx)).trans (neg_le_abs _)
  let a := (δ / ‖u‖) • u
  have ha : ‖a‖ = δ := by
    have hu' : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) hu0.symm
    rw [show ‖a‖ = ‖(δ / ‖u‖) • u‖ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hδ hu'), div_mul_cancel₀ _ hu0]
  have hmid : IntegrableOn f ({x | δ ≤ ‖x‖} ∩ Metric.closedBall 0 (R + ‖u‖)) := by
    have hm : MeasurableSet ({x : Point n | δ ≤ ‖x‖} ∩ Metric.closedBall 0 (R + ‖u‖)) :=
      (measurableSet_le measurable_const measurable_norm).inter Metric.isClosed_closedBall.measurableSet
    refine (integrableOn_const (C := f a)
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne).mono_nonneg
      hf.aestronglyMeasurable (ae_of_all _ hf0) ?_
    filter_upwards [ae_restrict_mem (μ := volume) hm] with x hx
    exact hrad a x (ha ▸ hδ) (ha ▸ hx.1)
  have hall : {x : Point n | ‖x‖ < δ} ∪
      ({x | δ ≤ ‖x‖} ∩ Metric.closedBall 0 (R + ‖u‖)) ∪
        {x | R + ‖u‖ ≤ ‖x‖} = univ := by
    ext x
    simp only [mem_union, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right, mem_univ, iff_true]
    grind
  have hi := (hsmall.union hmid).union htail
  rwa [hall, integrableOn_univ] at hi

private theorem swapInteraction {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hi : Integrable (interaction f h g)) : Integrable (interaction h f g) := by
  refine hi.swap.congr (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, interaction, Prod.fst_swap, Prod.snd_swap]
  rw [norm_sub_rev z.2 z.1, mul_comm (f z.2) (h z.1)]

private theorem translateEnergy {f h F H : Point n → ℝ} {g : ℝ → ℝ}
    (ht : CommonTranslate f h F H) : energy f h g = energy F H g := by
  obtain ⟨a, hf, hh⟩ := ht
  let e := (MeasurableEquiv.subRight a).prodCongr (MeasurableEquiv.subRight a)
  have he : MeasurePreserving e volume volume := by
    exact (measurePreserving_sub_right volume a).prod (measurePreserving_sub_right volume a)
  unfold energy
  rw [← he.integral_comp' (interaction F H g)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hf,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hh] with z hz hw
  change f z.1 = F (z.1 - a) at hz
  change h z.2 = H (z.2 - a) at hw
  have hd : (z.1 - a) - (z.2 - a) = z.1 - z.2 := by abel
  change f z.1 * h z.2 * g ‖z.1 - z.2‖ =
    F (z.1 - a) * H (z.2 - a) * g ‖(z.1 - a) - (z.2 - a)‖
  rw [hz, hw, hd]

private theorem interactionAdd (f h : Point n → ℝ) (k l : ℝ → ℝ) :
    interaction f h (fun r => k r + l r) = interaction f h k + interaction f h l := by
  funext z
  exact mul_add _ _ _

private theorem energyAdd {f h : Point n → ℝ} {k l : ℝ → ℝ}
    (hk : Integrable (interaction f h k)) (hl : Integrable (interaction f h l)) :
    energy f h (fun r => k r + l r) = energy f h k + energy f h l := by
  unfold energy
  rw [interactionAdd]
  exact integral_add hk hl

private theorem constEnergy {f h : Point n → ℝ} (c : ℝ) :
    energy f h (fun _ => c) = c * ((∫ x, f x) * ∫ y, h y) := by
  simp only [energy, interaction, mul_comm _ c, integral_const_mul]
  rw [Measure.volume_eq_prod (Point n) (Point n), integral_prod_mul]

private theorem integrableKernel {f h : Point n → ℝ} {k g : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hh : Measurable h) (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hk : Measurable k) (hm : Integrable (fun z : Point n × Point n => f z.1 * h z.2))
    (hi : Integrable (interaction f h g)) (hb : ∀ r, |k r| ≤ |g r| + C) :
    Integrable (interaction f h k) := by
  refine (hi.norm.add (hm.const_mul C)).mono' (measurableInteraction hf hh hk).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, interaction, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 _),
    abs_of_nonneg (hh0 _)]
  rw [mul_comm C, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (hf0 _) (hh0 _))

private def clip (g : ℝ → ℝ) (m : ℕ) (r : ℝ) := max (g r) (-(m : ℝ))

private theorem clipBound (g : ℝ → ℝ) (m : ℕ) (r : ℝ) : |clip g m r| ≤ |g r| := by
  have hm : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
  unfold clip
  by_cases h : -(m : ℝ) ≤ g r
  · rw [max_eq_left h]
  · have hh := le_of_not_ge h
    rw [max_eq_right hh, abs_of_nonpos hm, abs_of_nonpos (hh.trans hm)]
    exact neg_le_neg hh

private theorem clipLimit {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hg : Measurable g) (hi : Integrable (interaction f h g)) :
    Tendsto (fun m => energy f h (clip g m)) atTop (𝓝 (energy f h g)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖interaction f h g z‖)
    (fun m => (measurableInteraction hf hh (hg.max measurable_const)).aestronglyMeasurable)
    hi.norm (fun m => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · simp only [interaction, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 _),
      abs_of_nonneg (hh0 _)]
    exact mul_le_mul_of_nonneg_left (clipBound g m _) (mul_nonneg (hf0 _) (hh0 _))
  · obtain ⟨m, hm⟩ := exists_nat_gt (-g ‖z.1 - z.2‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with j hj
    have hc : (m : ℝ) ≤ j := by exact_mod_cast hj
    have hle : -(j : ℝ) ≤ g ‖z.1 - z.2‖ := by linarith
    simp [interaction, clip, max_eq_left hle]

private theorem signedComparison {f h F H : Point n → ℝ} {g : ℝ → ℝ}
    (hf : Rearrangement f F) (hh : Rearrangement h H)
    (hr : NonnegativeRiesz f h F H) (hfi : Integrable f) (hhi : Integrable h)
    (hFi : Integrable F) (hHi : Integrable H) (hg : Measurable g)
    (hga : AntitoneOn g (Ioi 0)) (hi : Integrable (interaction f h g))
    (hI : Integrable (interaction F H g)) : energy f h g ≤ energy F H g := by
  have hm := hfi.mul_prod hhi
  have hM := hFi.mul_prod hHi
  refine le_of_tendsto_of_tendsto'
    (clipLimit hf.1 hh.1 hf.2.2.1 hh.2.2.1 hg hi)
    (clipLimit hf.2.1 hh.2.1 hf.2.2.2.1 hh.2.2.2.1 hg hI) ?_
  intro m
  have hc : Measurable (clip g m) := hg.max measurable_const
  have hci := integrableKernel hf.1 hh.1 hf.2.2.1 hh.2.2.1 hc hm hi (C := 0)
    (fun r => by simpa using clipBound g m r)
  have hcI := integrableKernel hf.2.1 hh.2.1 hf.2.2.2.1 hh.2.2.2.1 hc hM hI (C := 0)
    (fun r => by simpa using clipBound g m r)
  have hmi : Integrable (interaction f h (fun _ => (m : ℝ))) := hm.mul_const _
  have hmI : Integrable (interaction F H (fun _ => (m : ℝ))) := hM.mul_const _
  have hk := hr (fun r => clip g m r + m) (hc.add measurable_const)
    (fun r => by
      change 0 ≤ max (g r) (-(m : ℝ)) + m
      linarith [le_max_right (g r) (-(m : ℝ))])
    (fun r hr s hs hrs => by
      change clip g m s + m ≤ clip g m r + m
      exact add_le_add_left (max_le_max_right _ (hga hr hs hrs)) _)
    (by rw [interactionAdd]; exact hci.add hmi)
    (by rw [interactionAdd]; exact hcI.add hmI)
  have hconst : energy f h (fun _ => (m : ℝ)) = energy F H (fun _ => (m : ℝ)) := by
    rw [constEnergy, constEnergy, massIntegral hf, massIntegral hh]
  have hle := hk.1
  rw [energyAdd hci hmi, energyAdd hcI hmI, hconst] at hle
  exact le_of_add_le_add_right hle

private def positivePart (t : ℝ) := if t ≤ 0 then 1 / (1 - t) else t + 1

private theorem measurablePart : Measurable positivePart :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)

private theorem partPos (t : ℝ) : 0 < positivePart t := by
  unfold positivePart
  split_ifs with h
  · exact div_pos zero_lt_one (by linarith)
  · linarith

private theorem partStrict : StrictMono positivePart := by
  intro a b hab
  unfold positivePart
  split_ifs with ha hb hb
  · exact (div_lt_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
  · have h : 1 / (1 - a) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    linarith
  · linarith
  · linarith

private theorem residualMono : Monotone (fun t => t - positivePart t) := by
  have aux : ∀ {a b : ℝ}, a ≤ b → b ≤ 0 →
      a - positivePart a ≤ b - positivePart b := by
    intro a b hab hb
    have ha := hab.trans hb
    have hd : 0 < (1 - a) * (1 - b) := mul_pos (by linarith) (by linarith)
    have he : 1 / (1 - b) - 1 / (1 - a) = (b - a) / ((1 - a) * (1 - b)) := by
      field_simp [show 1 - a ≠ 0 by linarith, show 1 - b ≠ 0 by linarith]
      ring
    have hden : 1 ≤ (1 - a) * (1 - b) := by nlinarith [mul_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)]
    have hle : (b - a) / ((1 - a) * (1 - b)) ≤ b - a :=
      (div_le_iff₀ hd).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hden)])
    simp only [positivePart, if_pos ha, if_pos hb]
    linarith
  intro a b hab
  by_cases hb : b ≤ 0
  · exact aux hab hb
  by_cases ha : a ≤ 0
  · have hh := aux ha (le_refl (0 : ℝ))
    rw [show positivePart 0 = 1 by norm_num [positivePart]] at hh
    change a - positivePart a ≤ b - positivePart b
    rw [show positivePart b = b + 1 from if_neg hb]
    linarith
  · simp [positivePart, if_neg ha, if_neg hb]

private theorem partBounds (t : ℝ) :
    |positivePart t| ≤ |t| + 1 ∧ |t - positivePart t| ≤ |t| + 1 := by
  by_cases ht : t ≤ 0
  · have hp := partPos t
    have hle : positivePart t ≤ 1 := by
      rw [positivePart, if_pos ht, div_le_iff₀ (by linarith)]
      linarith
    rw [abs_of_pos hp, abs_of_nonpos ht, abs_of_nonpos (by linarith : t - positivePart t ≤ 0)]
    constructor <;> linarith
  · have hpos : 0 ≤ t := (lt_of_not_ge ht).le
    rw [positivePart, if_neg ht, abs_of_nonneg hpos, abs_of_nonneg (by linarith : 0 ≤ t + 1)]
    constructor
    · exact le_rfl
    · rw [show t - (t + 1) = -1 by ring, abs_neg, abs_one]
      linarith

end OMA.SignedRiesz

open OMA.SignedRiesz

theorem OMA.solution : type_of% @OMA.S_mo_390230.main := by
  intro n hn f h F H g hf hh hfn hhn hr hg hga hi hI
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have heq : CommonTranslate f h F H → energy f h g = energy F H g := translateEnergy
  by_cases hn : ∃ R : ℝ, 0 < R ∧ g R < 0
  · obtain ⟨R, hR, hgR⟩ := hn
    have hFi := radialIntegrable hf.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hh.2.2.2.1
      (rearrangedNonzero hh hhn) hga hR hgR hI
    have hHi := radialIntegrable hh.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hf.2.2.2.1
      (rearrangedNonzero hf hfn) hga hR hgR (swapInteraction hI)
    have hfi := massIntegrable hf hFi
    have hhi := massIntegrable hh hHi
    let k := fun r => positivePart (g r)
    let l := fun r => g r - positivePart (g r)
    have hk : Measurable k := measurablePart.comp hg
    have hl : Measurable l := hg.sub hk
    have hka : StrictAntiOn k (Ioi 0) := fun _ ha _ hb hab => partStrict (hga ha hb hab)
    have hla : AntitoneOn l (Ioi 0) := fun _ ha _ hb hab =>
      residualMono (hga.antitoneOn ha hb hab)
    have hki := integrableKernel hf.1 hh.1 hf.2.2.1 hh.2.2.1 hk (hfi.mul_prod hhi) hi
      (fun r => (partBounds (g r)).1)
    have hkI := integrableKernel hf.2.1 hh.2.1 hf.2.2.2.1 hh.2.2.2.1 hk
      (hFi.mul_prod hHi) hI (fun r => (partBounds (g r)).1)
    have hli := integrableKernel hf.1 hh.1 hf.2.2.1 hh.2.2.1 hl (hfi.mul_prod hhi) hi
      (fun r => (partBounds (g r)).2)
    have hlI := integrableKernel hf.2.1 hh.2.1 hf.2.2.2.1 hh.2.2.2.1 hl
      (hFi.mul_prod hHi) hI (fun r => (partBounds (g r)).2)
    have hcompare := hr k hk (fun r => (partPos (g r)).le) hka.antitoneOn hki hkI
    have hcompare' := signedComparison hf hh hr hfi hhi hFi hHi hl hla hli hlI
    have hsum : (fun r => k r + l r) = g := by
      funext r
      dsimp [k, l]
      ring
    have h₁ := energyAdd hki hli
    have h₂ := energyAdd hkI hlI
    rw [hsum] at h₁ h₂
    refine ⟨by linarith [hcompare.1], ?_, heq⟩
    intro he
    exact hcompare.2 hka (by linarith [hcompare.1])
  · let k := fun r => max (g r) 0
    have hkg : ∀ r > 0, k r = g r := by
      intro r hr
      exact max_eq_left (le_of_not_gt fun h => hn ⟨r, hr, h⟩)
    have hka : StrictAntiOn k (Ioi 0) := by
      intro a ha b hb hab
      rw [hkg a ha, hkg b hb]
      exact hga ha hb hab
    have haux (a b : Point n → ℝ) : interaction a b g =ᵐ[volume] interaction a b k := by
      filter_upwards [aeOffDiagonal (n := n)] with z hz
      simp only [interaction, hkg _ hz]
    have hcompare := hr k (hg.max measurable_const) (fun r => le_max_right _ _)
      hka.antitoneOn (hi.congr (haux f h)) (hI.congr (haux F H))
    have h₁ : energy f h g = energy f h k := integral_congr_ae (haux f h)
    have h₂ : energy F H g = energy F H k := integral_congr_ae (haux F H)
    rw [h₁, h₂] at heq ⊢
    exact ⟨hcompare.1, hcompare.2 hka, heq⟩
