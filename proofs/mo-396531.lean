import OMAStatements.S_mo_396531

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate

namespace OMA.S_mo_396531_helpers

open OMA.S_mo_396531

private lemma line_mem (t : ℝ) : line t ∈ strip := by
  change 0 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < 1
  norm_num

private lemma strip_ne_one {z : ℂ} (hz : z ∈ strip) : z ≠ 1 := by
  intro e
  subst z
  exact (lt_irrefl (1 : ℝ)) hz.2

private lemma open_strip : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private lemma preconnected_strip : IsPreconnected strip := by
  have hc : Convex ℝ (Complex.re ⁻¹' Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap
  exact hc.isPreconnected

private lemma continuous_line : Continuous line := by
  change Continuous (fun t : ℝ => Complex.equivRealProdCLM.symm (1 / 2, t))
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

private lemma zeta_analytic {z : ℂ} (hz : z ∈ strip) :
    AnalyticAt ℂ riemannZeta z :=
  analyticOn_riemannZeta z (by simpa using strip_ne_one hz)

private lemma continuous_zeta_line : Continuous (fun t => riemannZeta (line t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (zeta_analytic (line_mem t)).continuousAt.comp continuous_line.continuousAt

private def field (z : ℂ) : ℂ := riemannZeta z * riemannZeta (1 - z)

private lemma reflect_mem {z : ℂ} (hz : z ∈ strip) : 1 - z ∈ strip := by
  change 0 < 1 - z.re ∧ 1 - z.re < 1
  exact ⟨sub_pos.mpr hz.2, sub_lt_self _ hz.1⟩

private lemma field_analytic : AnalyticOnNhd ℂ field strip := by
  intro z hz
  exact (zeta_analytic hz).mul
    ((zeta_analytic (reflect_mem hz)).comp
      (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun w : ℂ => 1 - w) z))

private lemma field_line (t : ℝ) :
    field (line t) = Complex.ofReal (‖riemannZeta (line t)‖ ^ 2) := by
  have h : 1 - line t = conj (line t) := by
    apply Complex.ext <;> norm_num [line]
  rw [field, h, riemannZeta_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private def trace (t : ℝ) : ℝ := ‖riemannZeta (line t)‖ ^ 2

private lemma continuous_trace : Continuous trace :=
  continuous_zeta_line.norm.pow 2

private lemma high_eq (b : ℝ) : high b = {t | Real.exp (2*b) < trace t} := by
  ext t
  change (riemannZeta (line t) ≠ 0 ∧ b < Real.log ‖riemannZeta (line t)‖) ↔ _
  have hn := norm_nonneg (riemannZeta (line t))
  have he := Real.exp_pos b
  rw [mem_ofPred_eq, show Real.exp (2*b) = Real.exp b ^ 2 by
    rw [two_mul, Real.exp_add, pow_two]]
  change _ ↔ Real.exp b ^ 2 < ‖riemannZeta (line t)‖ ^ 2
  constructor
  · rintro ⟨hne, hb⟩
    have hh := (Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hne)).mp hb
    nlinarith
  · intro hb
    have hp : Real.exp b < ‖riemannZeta (line t)‖ := by
      by_contra! h
      nlinarith
    have hpos := he.trans hp
    exact ⟨norm_pos_iff.mp hpos, (Real.lt_log_iff_exp_lt hpos).mpr hp⟩

private lemma open_high (b : ℝ) : IsOpen (high b) := by
  rw [high_eq]
  exact isOpen_lt continuous_const continuous_trace

private lemma bounded_zeros (a b : ℝ) :
    {z ∈ strip | z.im ∈ Icc a b ∧ riemannZeta z = 0}.Finite := by
  let R := Complex.equivRealProdCLM.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc a b)
  have hc : IsCompact R := (isCompact_Icc.prod isCompact_Icc).image
    Complex.equivRealProdCLM.symm.continuous
  refine (hc.inter_riemannZetaZeros_finite).subset ?_
  rintro z ⟨hz, hi, hzero⟩
  exact ⟨⟨(z.re,z.im), ⟨⟨hz.1.le, hz.2.le⟩, hi⟩, rfl⟩, mem_riemannZetaZeros.mpr hzero⟩

private lemma fintypes {a b : ℝ} (W : Set ℝ) (hw : W ⊆ Icc a b) :
    ∃ Z C : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ W ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0) ∧
      (∀ t, t ∈ C ↔ t ∈ W ∧ riemannZeta (line t) = 0) := by
  classical
  have hZ : {t | t ∈ W ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0}.Finite :=
    ((bounded_zeros a b).image Complex.im).subset (by
      rintro t ⟨ht, z, hz, rfl, hzero⟩
      exact ⟨z, ⟨hz, hw ht, hzero⟩, rfl⟩)
  have hC : {t | t ∈ W ∧ riemannZeta (line t) = 0}.Finite :=
    hZ.subset fun t ⟨ht, hzero⟩ => ⟨ht, line t, line_mem t, rfl, hzero⟩
  exact ⟨hZ.toFinset, hC.toFinset, fun _ => hZ.mem_toFinset, fun _ => hC.mem_toFinset⟩

private def shift (d : ℝ) (A : Set ℝ) : Set ℝ := (fun t => t+d) ⁻¹' A

private lemma shift_open {A : Set ℝ} (hA : IsOpen A) (d : ℝ) :
    IsOpen (shift d A) :=
  hA.preimage (continuous_id.add continuous_const)

private lemma shift_meas {A : Set ℝ} (hA : MeasurableSet A) (d : ℝ) :
    MeasurableSet (shift d A) :=
  hA.preimage (continuous_id.add continuous_const).measurable

private lemma shift_volume (A : Set ℝ) (d : ℝ) :
    volume (shift d A) = volume A :=
  measure_preimage_add_right volume d A

private lemma open_pair {A : Set ℝ} (ho : IsOpen A) (hn : A.Nonempty) :
    ∃ d : ℝ, 0 < d ∧ 0 < volume (A ∩ shift d A) := by
  obtain ⟨a, b, hab, hs⟩ := ho.exists_Ioo_subset hn
  refine ⟨(b-a)/4, by linarith, (ho.inter (shift_open ho _)).measure_pos volume ?_⟩
  refine ⟨(a+b)/2, hs ⟨by linarith, by linarith⟩, hs ⟨by linarith, by linarith⟩⟩

private lemma active_iff {W : Set ℝ} (ho : IsOpen W) (h : ℝ) :
    active W h ↔ (W ∩ high h).Nonempty := by
  constructor
  · rintro ⟨d, _, hd⟩
    by_contra hn
    have he : {t | t ∈ W ∧ t+d ∈ W ∧ t ∈ high h ∧ t+d ∈ high h} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun t ht => hn ⟨t, ht.1, ht.2.2.1⟩
    simp [overlap, he] at hd
  · intro hn
    obtain ⟨d, hd, hp⟩ := open_pair (ho.inter (open_high h)) hn
    refine ⟨d, hd, hp.trans_le (le_of_eq ?_)⟩
    unfold overlap
    apply congrArg (volume : Set ℝ → ℝ≥0∞)
    ext t
    change (t ∈ W ∧ t ∈ high h) ∧ (t+d ∈ W ∧ t+d ∈ high h) ↔
      t ∈ W ∧ t+d ∈ W ∧ t ∈ high h ∧ t+d ∈ high h
    tauto

private lemma overlap_full {E U : Set ℝ} (he : U ⊆ E) (d : ℝ) :
    overlap E U d = volume (U ∩ shift d U) := by
  unfold overlap
  apply congrArg (volume : Set ℝ → ℝ≥0∞)
  ext t
  change (_ ∧ _ ∧ _ ∧ _) ↔ t ∈ U ∧ t + d ∈ U
  exact ⟨fun ht => ⟨ht.1, ht.2.1⟩, fun ht => ⟨ht.1, ht.2, he ht.1, he ht.2⟩⟩

private lemma overlap_null {E U : Set ℝ} (he : ∀ t ∈ U, t ∉ E) (d : ℝ) :
    overlap E U d = 0 := by
  have hh : {t | t ∈ U ∧ t+d ∈ U ∧ t ∈ E ∧ t+d ∈ E} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ht => he t ht.1 ht.2.2.1
  simp [overlap, hh]

private lemma no_separation {W : Set ℝ} (ho : IsOpen W) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {c : ℝ}
    (he : ∀ U : Set ℝ, IsOpen U → U ⊆ W → ∀ d : ℝ, 0 < d →
      overlap {t | c < f t} U d = overlap {t | c < g t} U d)
    {x : ℝ} (hx : x ∈ W) (hcx : c < f x) (hxc : g x < c) : False := by
  let U := (W ∩ {t | c < f t}) ∩ {t | g t < c}
  have hu : IsOpen U := (ho.inter (isOpen_lt continuous_const hf)).inter
    (isOpen_lt hg continuous_const)
  obtain ⟨d, hd, hp⟩ := open_pair hu ⟨x, ⟨hx, hcx⟩, hxc⟩
  have h := he U hu (fun _ ht => ht.1.1) d hd
  rw [overlap_full (fun _ ht => ht.1.2),
    overlap_null (E := {t | c < g t}) (fun t ht hc => (not_lt_of_ge (show g t < c from ht.2).le) hc)] at h
  exact hp.ne' h

private lemma localized_trace {W : Set ℝ} (ho : IsOpen W) {h : ℝ} {F : ℂ → ℂ}
    (hf : fits W h F) {t : ℝ} (ht : t ∈ W ∩ high h) :
    (F (line t)).re = trace t := by
  let g : ℝ → ℝ := fun u => (F (line u)).re
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun u =>
    Complex.continuous_re.continuousAt.comp ((hf.1 _ (line_mem u)).continuousAt.comp
      continuous_line.continuousAt)
  have ht' : Real.exp (2*h) < trace t := by
    have := ht.2
    rwa [high_eq] at this
  have hobs (c : ℝ) (hc : Real.exp (2*h) < c) :
      ∀ U : Set ℝ, IsOpen U → U ⊆ W → ∀ d : ℝ, 0 < d →
        overlap {t | c < g t} U d = overlap {t | c < trace t} U d := by
    have hp := (Real.exp_pos (2*h)).trans hc
    have hlog := (Real.lt_log_iff_exp_lt hp).mpr hc
    have hh := hf.2.2 (Real.log c / 2) (by linarith : h ≤ Real.log c / 2)
    intro U hU hUW d hd
    specialize hh U hU hUW d hd
    rw [high_eq, show 2 * (Real.log c / 2) = Real.log c by ring, Real.exp_log hp] at hh
    exact hh
  change g t = trace t
  rcases lt_trichotomy (g t) (trace t) with hlt | heq | hgt
  · obtain ⟨c, hc, hct⟩ := exists_between (max_lt hlt ht')
    exact (no_separation ho continuous_trace hg
      (fun U hU hUW d hd => (hobs c ((le_max_right _ _).trans_lt hc) U hU hUW d hd).symm)
      ht.1 hct ((le_max_left _ _).trans_lt hc)).elim
  · exact heq
  · obtain ⟨c, hc, hct⟩ := exists_between hgt
    exact (no_separation ho hg continuous_trace (hobs c (ht'.trans hc)) ht.1 hct hc).elim

private lemma line_identity {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F strip)
    (hG : AnalyticOnNhd ℂ G strip) {A : Set ℝ} (ho : IsOpen A) (hn : A.Nonempty)
    (he : ∀ t ∈ A, F (line t) = G (line t)) : EqOn F G strip := by
  obtain ⟨t, ht⟩ := hn
  apply hF.eqOn_of_preconnected_of_frequently_eq hG preconnected_strip (line_mem t)
  have htend : Tendsto line (𝓝[>] t) (𝓝[≠] line t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_line.continuousAt.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun hh => (show t < x from hx).ne ((congrArg Complex.im (show line x = line t from hh)).symm)
  exact htend.frequently <| (eventually_nhdsWithin_of_eventually_nhds
    (ho.mem_nhds ht)).frequently.mono fun x hx => he x hx

private lemma zeta_order_finite {z : ℂ} (hz : z ∈ strip) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  intro h
  let H : Set ℂ := Complex.re ⁻¹' Iio 1
  have hH : IsPreconnected H :=
    ((convex_Iio (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hza : AnalyticOnNhd ℂ riemannZeta H := by
    intro w hw
    apply analyticOn_riemannZeta
    intro he
    have hw' : w.re < 1 := hw
    have he' : w = 1 := he
    simp [he'] at hw'
  have he := hza.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℂ))) hH (show z ∈ H from hz.2)
    (analyticOrderAt_eq_top.mp h)
  have h0 := he (show (0 : ℂ) ∈ H by change (0 : ℝ) < 1; norm_num)
  rw [riemannZeta_zero] at h0
  norm_num at h0

private lemma some_active {W : Set ℝ} (ho : IsOpen W) (hn : W.Nonempty) :
    ∃ h, active W h := by
  have hne : ∃ t ∈ W, riemannZeta (line t) ≠ 0 := by
    by_contra! h
    obtain ⟨t, ht⟩ := hn
    have he := line_identity (fun _ hz => zeta_analytic hz)
      (analyticOnNhd_const (v := (0 : ℂ))) ho ⟨t, ht⟩ h
    have he' : ∀ᶠ z in 𝓝 (line t), riemannZeta z = 0 := by
      filter_upwards [open_strip.mem_nhds (line_mem t)] with z hz using he hz
    exact zeta_order_finite (line_mem t) (analyticOrderAt_eq_top.mpr he')
  obtain ⟨t, ht, ht'⟩ := hne
  refine ⟨Real.log ‖riemannZeta (line t)‖ - 1, (active_iff ho _).mpr ⟨t, ht, ht', ?_⟩⟩
  linarith

private lemma field_fits (W : Set ℝ) (h : ℝ) : fits W h field := by
  refine ⟨field_analytic, fun t => by simp only [field_line, Complex.ofReal_im], ?_⟩
  intro b _ U _ _ d _
  rw [high_eq]
  congr 1
  ext t
  simp only [field_line, Complex.ofReal_re, trace, mem_ofPred_eq]

private lemma fits_eq {W : Set ℝ} (ho : IsOpen W) {h : ℝ} (ha : active W h)
    {F : ℂ → ℂ} (hf : fits W h F) : EqOn F field strip := by
  apply line_identity hf.1 field_analytic (ho.inter (open_high h)) ((active_iff ho h).mp ha)
  intro t ht
  apply Complex.ext
  · simpa only [field_line, Complex.ofReal_re, trace] using localized_trace ho hf ht
  · simp only [field_line, Complex.ofReal_im, hf.2.1 t]

private lemma order_reflect {z : ℂ} (hz : z ∈ strip) :
    analyticOrderAt (fun w : ℂ => riemannZeta (1-w)) z =
      analyticOrderAt riemannZeta (1-z) := by
  let n := analyticOrderNatAt riemannZeta (1-z)
  have hc : analyticOrderAt riemannZeta (1-z) = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (zeta_order_finite (reflect_mem hz))).symm
  obtain ⟨g, hg, hgn, he⟩ :=
    ((zeta_analytic (reflect_mem hz)).analyticOrderAt_eq_natCast).mp hc
  have ha : AnalyticAt ℂ (fun w : ℂ => 1-w) z := analyticAt_const.sub analyticAt_id
  have hb : AnalyticAt ℂ (fun w : ℂ => riemannZeta (1-w)) z :=
    (zeta_analytic (reflect_mem hz)).comp ha
  rw [hc, hb.analyticOrderAt_eq_natCast]
  refine ⟨fun w => (-1 : ℂ)^n * g (1-w), analyticAt_const.mul (hg.comp ha),
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hgn, ?_⟩
  have he' := ha.continuousAt.tendsto.eventually he
  filter_upwards [he'] with w hw
  change riemannZeta (1-w) = (w-z)^n • ((-1 : ℂ)^n * g (1-w))
  change riemannZeta (1-w) = ((1-w)-(1-z))^n • g (1-w) at hw
  rw [hw, show (1-w)-(1-z) = (w-z)*(-1) by ring, mul_pow]
  simp [smul_eq_mul, mul_assoc]

private lemma order_field {z : ℂ} (hz : z ∈ strip) :
    analyticOrderNatAt field z =
      analyticOrderNatAt riemannZeta z + analyticOrderNatAt riemannZeta (1-z) := by
  have he : analyticOrderAt field z = analyticOrderAt riemannZeta z +
      analyticOrderAt riemannZeta (1-z) := by
    rw [← order_reflect hz]
    exact analyticOrderAt_smul (zeta_analytic hz)
      ((zeta_analytic (reflect_mem hz)).comp
        (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun w : ℂ => 1-w) z))
  change (analyticOrderAt field z).toNat = _
  rw [he, ENat.toNat_add (zeta_order_finite hz) (zeta_order_finite (reflect_mem hz))]
  rfl

private lemma weight_reflect (t x : ℝ) :
    weight field t x = weight riemannZeta t x + weight riemannZeta (-t) (1-x) := by
  have hiff : (0 < 1-x ∧ 1-x < 1) ↔ (0 < x ∧ x < 1) := by
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases hx : 0 < x ∧ x < 1
  · have he : (1 - (⟨x,t⟩ : ℂ)) = ⟨1-x,-t⟩ := by
      apply Complex.ext <;> simp
    unfold weight
    rw [if_pos hx, if_pos hx, if_pos (hiff.mpr hx), order_field hx, he]
  · unfold weight
    rw [if_neg hx, if_neg hx, if_neg (mt hiff.mp hx), add_zero]

private lemma order_conj {z : ℂ} (hz : z ∈ strip) :
    analyticOrderAt riemannZeta (conj z) = analyticOrderAt riemannZeta z := by
  let n := analyticOrderNatAt riemannZeta z
  have hc : analyticOrderAt riemannZeta z = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (zeta_order_finite hz)).symm
  obtain ⟨g, hg, hgn, he⟩ := ((zeta_analytic hz).analyticOrderAt_eq_natCast).mp hc
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
    have ht := (Complex.continuous_conj.continuousAt (x := conj z)).tendsto
    rwa [Complex.conj_conj] at ht
  have ha : AnalyticAt ℂ (fun w : ℂ => conj (g (conj w))) (conj z) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [ht.eventually hg.eventually_analyticAt] with w hw
    have hw' := hw.differentiableAt.conj_conj
    rwa [Complex.conj_conj] at hw'
  rw [hc, (zeta_analytic (show conj z ∈ strip from hz)).analyticOrderAt_eq_natCast]
  refine ⟨_, ha, by simpa using hgn, ?_⟩
  filter_upwards [ht.eventually he] with w hw
  have hw' := congrArg (conj : ℂ → ℂ) hw
  simpa [riemannZeta_conj, smul_eq_mul] using hw'

private lemma weight_conj (t x : ℝ) :
    weight riemannZeta (-t) x = weight riemannZeta t x := by
  unfold weight
  split_ifs with hx
  · have he : (⟨x,-t⟩ : ℂ) = conj (⟨x,t⟩ : ℂ) := rfl
    rw [he]
    exact congrArg ENat.toNat (order_conj hx)
  · rfl

private lemma finite_support_weight (t : ℝ) :
    (Function.support (weight riemannZeta t)).Finite := by
  refine ((bounded_zeros t t).image Complex.re).subset ?_
  intro x hx
  have hn : weight riemannZeta t x ≠ 0 := hx
  have hs : (⟨x,t⟩ : ℂ) ∈ strip := by
    by_contra ht
    exact hn (if_neg ht)
  have hz : riemannZeta (⟨x,t⟩ : ℂ) = 0 := by
    by_contra he
    have ho := analyticOrderAt_eq_zero.mpr (Or.inr he)
    exact hn (by simp [weight, analyticOrderNatAt, ho])
  exact ⟨⟨x,t⟩, ⟨hs, by simp, hz⟩, rfl⟩

private lemma field_count (t : ℝ) :
    countAt field t = 2 * countAt riemannZeta t := by
  let e : ℝ ≃ ℝ := (show Function.Involutive (fun x : ℝ => 1-x) by intro x; dsimp; ring).toPerm _
  unfold countAt
  simp only [weight_reflect, weight_conj]
  have h₁ := finite_support_weight t
  have h₂ : (Function.support (fun x => weight riemannZeta t (1-x))).Finite :=
    h₁.preimage e.injective.injOn
  rw [finsum_add_distrib h₁ h₂]
  change (∑ᶠ x, weight riemannZeta t x) + (∑ᶠ x, weight riemannZeta t (e x)) = _
  rw [finsum_comp_equiv e, two_mul]

private lemma count_congr {F G : ℂ → ℂ} (he : EqOn F G strip) (t : ℝ) :
    countAt F t = countAt G t := by
  unfold countAt
  congr 1
  funext x
  by_cases hx : 0 < x ∧ x < 1
  · have hev : F =ᶠ[𝓝 (⟨x,t⟩ : ℂ)] G := by
      filter_upwards [open_strip.mem_nhds (show (⟨x,t⟩ : ℂ) ∈ strip from hx)] with z hz
      exact he hz
    rw [weight, weight, if_pos hx, if_pos hx]
    exact congrArg ENat.toNat (analyticOrderAt_congr hev)
  · simp [weight, hx]

private lemma zeta_count_pos {t : ℝ}
    (ht : ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0) : 0 < countAt riemannZeta t := by
  classical
  obtain ⟨z, hz, rfl, hzero⟩ := ht
  have horder : analyticOrderAt riemannZeta z ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨zeta_analytic hz, hzero⟩
  have hn : weight riemannZeta z.im z.re ≠ 0 := by
    have hh := Nat.cast_analyticOrderNatAt (zeta_order_finite hz)
    intro h
    change (if 0 < z.re ∧ z.re < 1 then analyticOrderNatAt riemannZeta z else 0) = 0 at h
    rw [if_pos (show 0 < z.re ∧ z.re < 1 from hz)] at h
    exact horder (by simpa [h] using hh.symm)
  let s := (finite_support_weight z.im).toFinset
  have hs : z.re ∈ s := (finite_support_weight z.im).mem_toFinset.mpr hn
  unfold countAt
  rw [finsum_eq_sum_of_support_subset _ (s := s)
    (fun x hx => (finite_support_weight z.im).mem_toFinset.mpr hx)]
  exact (Nat.pos_of_ne_zero hn).trans_le (Finset.single_le_sum (f := weight riemannZeta z.im)
    (fun _ _ => Nat.zero_le _) hs)

private lemma recover_eq {F : ℂ → ℂ} (he : EqOn F field strip) :
    recovered F = countAt riemannZeta := by
  funext t
  unfold recovered
  rw [count_congr he t, field_count]
  omega

private lemma low_identity {W E : Set ℝ} (hE : MeasurableSet E)
    (hW : MeasurableSet W) (d : ℝ) :
    volume (domain W d ∩ E) + volume (domain W d ∩ shift d E) +
      volume ((W \ E) ∩ shift d (W \ E)) =
      overlap E W d + volume (domain W d) := by
  let D := domain W d
  let A := D ∩ E
  let B := D ∩ shift d E
  have hD : MeasurableSet D := hW.inter (shift_meas hW d)
  have hA : MeasurableSet A := hD.inter hE
  have hB : MeasurableSet B := hD.inter (shift_meas hE d)
  have h₁ : D ∩ (A ∪ B) = A ∪ B := by
    ext x
    simp only [A, B, Set.mem_inter_iff, Set.mem_union]
    tauto
  have h₂ : (W \ E) ∩ shift d (W \ E) = D \ (A ∪ B) := by
    ext x
    simp only [D, A, B, domain, shift, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  have h₃ : overlap E W d = volume (A ∩ B) := by
    unfold overlap
    congr 1
    ext x
    simp only [D, A, B, domain, shift, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
    tauto
  change volume A + volume B + _ = _ + volume D
  rw [h₂, h₃, ← measure_union_add_inter A hB, ← measure_sdiff_add_inter D (hA.union hB), h₁]
  abel

private lemma pair_le (A B : Set ℝ) (d : ℝ) :
    volume (A ∩ shift d A) ≤ volume (B ∩ shift d B) + 2 * volume (A \ B) := by
  have h : A ∩ shift d A ⊆ (B ∩ shift d B) ∪ ((A \ B) ∪ shift d (A \ B)) := by
    intro x hx
    by_cases h₁ : x ∈ B <;> by_cases h₂ : x+d ∈ B
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr (Or.inr ⟨hx.2, h₂⟩)
    · exact Or.inr (Or.inl ⟨hx.1, h₁⟩)
    · exact Or.inr (Or.inl ⟨hx.1, h₁⟩)
  refine (measure_mono (μ := volume) h).trans ((measure_union_le (μ := volume) _ _).trans ?_)
  rw [two_mul]
  apply add_le_add le_rfl
  simpa only [shift_volume] using
    (measure_union_le (μ := volume) (A \ B) (shift d (A \ B)))

private lemma tube_overlap (r d x y : ℝ) :
    volume (tube r x ∩ shift d (tube r y)) =
      ENNReal.ofReal (2*r - |(y-x)-d|) := by
  have hh : shift d (tube r y) = Ioo (y-r-d) (y+r-d) := by
    ext z
    change (y-r < z+d ∧ z+d < y+r) ↔ (y-r-d < z ∧ z < y+r-d)
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  rw [hh, tube, Ioo_inter_Ioo, Real.volume_Ioo]
  congr 1
  rcases le_total x (y-d) with h | h
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring

private lemma tube_union (S : Finset ℝ) (r d : ℝ) :
    tubes S r ∩ shift d (tubes S r) =
      ⋃ x ∈ S, ⋃ y ∈ S, tube r x ∩ shift d (tube r y) := by
  ext t
  simp only [tubes, shift, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨x,hx,htx⟩,⟨y,hy,hty⟩⟩
    exact ⟨x,hx,y,hy,htx,hty⟩
  · rintro ⟨x,hx,y,hy,htx,hty⟩
    exact ⟨⟨x,hx,htx⟩,⟨y,hy,hty⟩⟩

private lemma tubes_le (S : Finset ℝ) (r d : ℝ) :
    volume (tubes S r ∩ shift d (tubes S r)) ≤ tents S r d := by
  rw [tube_union, tents]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  simpa only [tube_overlap] using
    (measure_biUnion_finset_le (μ := volume) S (fun y => tube r x ∩ shift d (tube r y)))

private lemma tubes_eq {S : Finset ℝ} {r : ℝ}
    (hS : (↑S : Set ℝ).PairwiseDisjoint (tube r)) (d : ℝ) :
    volume (tubes S r ∩ shift d (tubes S r)) = tents S r d := by
  have hm (x y : ℝ) : MeasurableSet (tube r x ∩ shift d (tube r y)) :=
    isOpen_Ioo.measurableSet.inter (shift_meas isOpen_Ioo.measurableSet d)
  rw [tube_union, tents, measure_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro x _
    rw [measure_biUnion_finset]
    · simp only [tube_overlap]
    · intro y hy z hz hyz
      refine Set.disjoint_left.mpr fun t ht ht' => ?_
      exact Set.disjoint_left.mp (hS hy hz hyz) ht.2 ht'.2
    · exact fun y _ => hm x y
  · intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun t ht ht' => ?_
    simp only [Set.mem_iUnion, exists_prop] at ht ht'
    obtain ⟨u, _, hu⟩ := ht
    obtain ⟨v, _, hv⟩ := ht'
    exact Set.disjoint_left.mp (hS hx hy hxy) hu.1 hv.1
  · exact fun x _ => MeasurableSet.biUnion (Set.to_countable _) (fun y _ => hm x y)

private lemma compare_aux {W : Set ℝ} (ho : IsOpen W) (h : ℝ) (S : Finset ℝ) :
    comparison W h S := by
  have hi (d : ℝ) := low_identity (open_high h).measurableSet ho.measurableSet d
  change (∀ r : ℝ, 0 < r → ∀ d : ℝ, _) ∧ _
  constructor
  · intro r _ d
    calc
      _ = margins W h d + volume ((W \ high h) ∩ shift d (W \ high h)) := (hi d).symm
      _ ≤ _ := by
        rw [add_assoc]
        exact add_le_add le_rfl ((pair_le _ _ d).trans (add_le_add (tubes_le S r d) le_rfl))
  · intro r _ hS d
    calc
      _ = margins W h d + volume (tubes S r ∩ shift d (tubes S r)) := by rw [tubes_eq hS]
      _ ≤ _ := by
        rw [← hi d, add_assoc]
        exact add_le_add le_rfl (pair_le _ _ d)

private lemma weighted_aux {W : Set ℝ} (ho : IsOpen W) (h : ℝ) (Z : Finset ℝ)
    (hZ : ∀ t ∈ Z, 0 < countAt riemannZeta t) :
    weightedComparison W h Z := by
  let M : ℝ≥0∞ := ↑(Z.sup (countAt riemannZeta) ^ 2)
  have hlo (r d : ℝ) : tents Z r d ≤ weightedTents Z r d := by
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    nth_rw 1 [← one_mul (ENNReal.ofReal _)]
    gcongr
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (hZ x hx).ne' (hZ y hy).ne'))
  have hhi (r d : ℝ) : weightedTents Z r d ≤ M * tents Z r d := by
    unfold weightedTents tents
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    apply mul_le_mul_left
    dsimp [M]
    exact_mod_cast (show countAt riemannZeta x * countAt riemannZeta y ≤
      Z.sup (countAt riemannZeta) ^ 2 by
      rw [pow_two]
      exact Nat.mul_le_mul (Finset.le_sup hx) (Finset.le_sup hy))
  have hc := compare_aux ho h Z
  change (∀ r : ℝ, 0 < r → ∀ d : ℝ, _) ∧
    (∀ r : ℝ, 0 < r → (↑Z : Set ℝ).PairwiseDisjoint (tube r) → ∀ d : ℝ,
      M * margins W h d + weightedTents Z r d ≤ _)
  constructor
  · intro r hr d
    exact (hc.1 r hr d).trans (add_le_add (add_le_add le_rfl (hlo r d)) le_rfl)
  · intro r hr hd d
    calc
      _ ≤ M * margins W h d + M * tents Z r d := add_le_add le_rfl (hhi r d)
      _ = M * (margins W h d + tents Z r d) := (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul_right (hc.2 r hr hd d) M

private lemma small_disjoint (S : Finset ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (↑S : Set ℝ).PairwiseDisjoint (tube r) := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < |x-y| / 2 := by
    simp only [eventually_all_finset]
    intro x _ y _
    by_cases h : x = y
    · simp [h]
    · have hp : 0 < |x-y| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
      exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hp)).mono fun r hr _ => hr
  filter_upwards [he] with r hr
  intro x hx y hy hxy
  refine Set.disjoint_left.mpr fun t ht hu => ?_
  have h₁ := hr x hx y hy hxy
  change x-r < t ∧ t < x+r at ht
  change y-r < t ∧ t < y+r at hu
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₁
    linarith [ht.2, hu.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁
    linarith [ht.1, hu.2]

private lemma small_covered {W : Set ℝ} (ho : IsOpen W) (h : ℝ) (C : Finset ℝ)
    (hC : ∀ t ∈ C, t ∈ W ∧ riemannZeta (line t) = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), tubes C r ⊆ W \ high h := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ C, tube r x ⊆ W \ high h := by
    rw [eventually_all_finset]
    intro x hx
    let A := W ∩ {t | trace t < Real.exp (2*h)}
    have ha : IsOpen A := ho.inter (isOpen_lt continuous_trace continuous_const)
    have hxa : x ∈ A := ⟨(hC x hx).1, by
      change trace x < _
      simp [trace, (hC x hx).2, Real.exp_pos]⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ha x hxa
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)] with r hr t ht
    have ht' : t ∈ A := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change x-r < t ∧ t < x+r at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine ⟨ht'.1, ?_⟩
    rw [high_eq]
    exact not_lt_of_ge (le_of_lt (show trace t < _ from ht'.2))
  filter_upwards [he] with r hr
  intro t ht
  simp only [tubes, Set.mem_iUnion, exists_prop] at ht
  obtain ⟨x, hx, ht⟩ := ht
  exact hr x hx ht

end OMA.S_mo_396531_helpers

open OMA.S_mo_396531 OMA.S_mo_396531_helpers in
theorem OMA.solution : type_of% @OMA.S_mo_396531.main := by
  intro T θ y hT _ _
  let W := window T θ y
  have ho : IsOpen W := isOpen_Ioo
  have hp : 0 < (Real.log T) ^ θ := Real.rpow_pos_of_pos (Real.log_pos hT) θ
  have hw : W.Nonempty := ⟨y, by
    change y - (Real.log T) ^ θ / 2 < y ∧ y < y + (Real.log T) ^ θ / 2
    constructor <;> linarith⟩
  obtain ⟨Z, C, hZ, hC⟩ := fintypes W (Ioo_subset_Icc_self (a := y - (Real.log T) ^ θ / 2)
    (b := y + (Real.log T) ^ θ / 2))
  have hCZ : (↑C : Set ℝ) ⊆ ↑Z := by
    intro t ht
    obtain ⟨htw, hzero⟩ := (hC t).mp ht
    exact (hZ t).mpr ⟨htw, line t, line_mem t, rfl, hzero⟩
  have ha := some_active ho hw
  have hm (h : ℝ) (hh : active W h) :
      montgomery (countAt riemannZeta) ↔ ∃ F, fits W h F ∧ montgomery (recovered F) := by
    constructor
    · intro hm
      exact ⟨field, field_fits W h, (recover_eq (fun _ _ => rfl)).symm ▸ hm⟩
    · rintro ⟨F, hF, hm⟩
      rwa [recover_eq (fits_eq ho hh hF)] at hm
  refine ⟨⟨Z, C, hZ, hC, ?_⟩, active_iff ho, ha, ?_, bounded_zeros, ?_⟩
  · intro h
    refine ⟨compare_aux ho h Z, weighted_aux ho h Z (fun t ht =>
      zeta_count_pos ((hZ t).mp ht).2), compare_aux ho h C, ?_⟩
    have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    filter_upwards [small_disjoint Z, small_covered ho h C (fun t ht => (hC t).mp ht), hpos]
      with r hr hcov hrpos
    refine ⟨hr, fun d => ?_⟩
    have hCdis : (↑C : Set ℝ).PairwiseDisjoint (tube r) :=
      fun _ hx _ hy hxy => hr (hCZ hx) (hCZ hy) hxy
    simpa [Set.sdiff_eq_empty.mpr hcov] using (compare_aux ho h C).2 r hrpos hCdis d
  · constructor
    · intro hmont
      obtain ⟨h, hh⟩ := ha
      obtain ⟨F, hF, hmF⟩ := (hm h hh).mp hmont
      exact ⟨h, F, hh, hF, hmF⟩
    · rintro ⟨h, F, hh, hF, hmF⟩
      exact (hm h hh).mpr ⟨F, hF, hmF⟩
  · intro h hh
    refine ⟨⟨field, field_fits W h⟩, ?_, hm h hh⟩
    intro F hF
    have he := fits_eq ho hh hF
    refine ⟨fun b => ?_, fun t => (count_congr he t).trans (field_count t), fun K => ?_⟩
    · rw [high_eq]
      ext t
      simp only [Set.mem_ofPred_eq, he (line_mem t), field_line, Complex.ofReal_re, trace]
    · rw [recover_eq he]
