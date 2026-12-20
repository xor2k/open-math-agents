import OMAStatements.S_mo_398277
import Mathlib
open Set Filter Topology MeasureTheory
open scoped ContDiff
open OMA.S_mo_398277
noncomputable section
namespace OMA_Helpers
abbrev C := Coordinates
abbrev A := Ambient
abbrev D := C →L[ℝ] ℝ
abbrev P := A × (A →L[ℝ] A)
open Module
section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

lemma completeMap (L : X →L[ℝ] Y) (hs : Function.Surjective L)
    (hd : finrank ℝ X = finrank ℝ (Y × Z)) :
    ∃ B : X →L[ℝ] Z, ∃ E : X ≃L[ℝ] Y × Z, E.toContinuousLinearMap = L.prod B := by
  have h := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hd, finrank_prod] at h
  let i := LinearEquiv.ofFinrankEq _ _ (Nat.add_left_cancel h)
  obtain ⟨b,hb⟩ := i.toLinearMap.exists_extend
  let B := b.toContinuousLinearMap
  let T := (L.prod B).toLinearMap
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 ?_
    intro x hx
    have h1 : L x = 0 := congrArg Prod.fst hx
    have h2 : b x = 0 := congrArg Prod.snd hx
    let u : LinearMap.ker L.toLinearMap := ⟨x,h1⟩
    have hu : i u = 0 := by
      change i.toLinearMap u = 0
      rw [← hb]
      exact h2
    exact congrArg Subtype.val (i.injective (hu.trans (map_zero i).symm))
  exact ⟨B, (LinearEquiv.ofBijective T ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩).toContinuousLinearEquiv, rfl⟩

variable [MeasurableSpace Z] [BorelSpace Z]
lemma localNull (μ : Measure Z) [μ.IsAddHaarMeasure] (π : X →L[ℝ] Z)
    (g : X → Y) (s : Set X) (hd : finrank ℝ X = finrank ℝ (Y × Z))
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x ∧ g x = 0 ∧ Function.Surjective (fderiv ℝ g x) ∧
      ∃ v, v ≠ 0 ∧ fderiv ℝ g x v = 0 ∧ π v = 0)
    (a : X) (ha : a ∈ s) : ∃ U ∈ 𝓝 a, μ (π '' (s ∩ U)) = 0 := by
  obtain ⟨B,E,hE⟩ := completeMap _ (hg a ha).2.2.1 hd
  let F := fun x => (g x, B x)
  have hc : ContDiffAt ℝ 1 F a := (hg a ha).1.prodMk B.contDiff.contDiffAt
  have he : HasFDerivAt F E.toContinuousLinearMap a := by
    rw [hE]
    exact ((hg a ha).1.differentiableAt one_ne_zero).hasFDerivAt.prodMk B.hasFDerivAt
  let I := hc.localInverse he one_ne_zero
  have hi : ContDiffAt ℝ 1 I (F a) := hc.to_localInverse he one_ne_zero
  have hl : ∀ᶠ x in 𝓝 a, I (F x) = x := by
    have hh := hc.hasStrictFDerivAt one_ne_zero
    rw [he.fderiv] at hh
    exact hh.eventually_left_inverse
  let U := {x | (∀ᶠ y in 𝓝 x, I (F y) = y) ∧ DifferentiableAt ℝ I (F x)}
  have hu : U ∈ 𝓝 a := by
    filter_upwards [eventually_eventually_nhds.mpr hl,
      hc.continuousAt.eventually (hi.eventually (by simp))] with x hx hy
    exact ⟨hx,hy.differentiableAt one_ne_zero⟩
  let j := ContinuousLinearMap.inr ℝ Y Z
  let f := π ∘ I ∘ j
  let t := {z | DifferentiableAt ℝ f z ∧ ¬ Function.Injective (fderiv ℝ f z)}
  have ht : μ (f '' t) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ f)
    · exact fun z hz => hz.1.hasFDerivAt.hasFDerivWithinAt
    · intro z hz
      change LinearMap.det (fderiv ℝ f z).toLinearMap = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
      exact hz.2
  refine ⟨U,hu,measure_mono_null ?_ ht⟩
  rintro _ ⟨x,⟨hx,hux⟩,rfl⟩
  obtain ⟨hcx,hzero,_,v,hv,hgv,hpv⟩ := hg x hx
  have hj : j (B x) = F x := Prod.ext hzero.symm rfl
  have hix := hux.2.hasFDerivAt
  have hfx : HasFDerivAt F ((fderiv ℝ g x).prod B) x :=
    (hcx.differentiableAt one_ne_zero).hasFDerivAt.prodMk B.hasFDerivAt
  have hlx : I ∘ F =ᶠ[𝓝 x] id := hux.1
  have hid := ((hix.comp x hfx).congr_of_eventuallyEq hlx.symm).unique (hasFDerivAt_id x)
  have hvv : fderiv ℝ I (F x) (j (B v)) = v := by
    have eq : j (B v) = ((fderiv ℝ g x).prod B) v := Prod.ext hgv.symm rfl
    rw [eq]
    exact DFunLike.congr_fun hid v
  rw [← hj] at hix
  have hf := π.hasFDerivAt.comp (B x) (hix.comp (B x) j.hasFDerivAt)
  refine ⟨B x, ⟨hf.differentiableAt, ?_⟩, ?_⟩
  · intro hin
    apply hv
    have hz : fderiv ℝ f (B x) (B v) = 0 := by
      unfold f
      rw [hf.fderiv,hj]
      change π (fderiv ℝ I (F x) (j (B v))) = 0
      rw [hvv,hpv]
    have hb := hin (hz.trans (map_zero _).symm)
    rw [hb,map_zero,map_zero] at hvv
    exact hvv.symm
  · change π (I (j (B x))) = π x
    rw [hj]
    exact congrArg π hlx.eq_of_nhds

lemma globalNull (μ : Measure Z) [μ.IsAddHaarMeasure] (π : X →L[ℝ] Z)
    (g : X → Y) (s : Set X) (hd : finrank ℝ X = finrank ℝ (Y × Z))
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x ∧ g x = 0 ∧ Function.Surjective (fderiv ℝ g x) ∧
      ∃ v, v ≠ 0 ∧ fderiv ℝ g x v = 0 ∧ π v = 0) : μ (π '' s) = 0 := by
  choose! U hU hμ using localNull μ π g s hd hg
  obtain ⟨t,ht,hts,hcov⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover U hU
  have := ht.to_subtype
  refine measure_mono_null ?_ (measure_iUnion_null (fun x : t => hμ x (hts x x.property)))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion.mpr ⟨⟨y,hy⟩,x,⟨hx,hxy⟩,rfl⟩
end

lemma dimD : finrank ℝ D = finrank ℝ C :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := C) (F' := ℝ)).symm.finrank_eq.trans
    Subspace.dual_finrank_eq

lemma onto {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] D) (h : ∀ w : C, (∀ v, L v w = 0) → w = 0) :
    Function.Surjective L := by
  let T : C →ₗ[ℝ] Module.Dual ℝ D :=
    LinearMap.toContinuousLinearMap.symm.toLinearMap.comp
      (ContinuousLinearMap.apply ℝ ℝ).toLinearMap
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 ?_
    intro x hx
    exact h x fun v => DFunLike.congr_fun hx (L v)
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, dimD])).mp hi
  apply (LinearMap.dualMap_injective_iff (f := L.toLinearMap)).mp
  refine (injective_iff_map_eq_zero _).2 ?_
  intro f hf
  obtain ⟨x,rfl⟩ := hs f
  rw [h x (fun v => DFunLike.congr_fun hf v), map_zero]

def lin (p : P) := ContinuousLinearMap.id ℝ A + p.2
def act (p : P) (y : A) := lin p y + p.1
def grad (e : C → A) (h : A → ℝ) (z : C × P) : D :=
  (fderiv ℝ h (act z.2 (e z.1))).comp ((lin z.2).comp (fderiv ℝ e z.1))

lemma lin_inj {p : P} (hp : ‖p.2‖ < 1) : Function.Injective (lin p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : p.2 x = -x := by
    have : x + p.2 x = 0 := hx
    rw [add_comm] at this
    exact eq_neg_of_add_eq_zero_left this
  have h2 := p.2.le_opNorm x
  rw [h1, norm_neg] at h2
  by_contra hx0
  have := norm_pos_iff.2 hx0
  nlinarith

lemma act_smooth (q : P) : ContDiff ℝ ∞ (act q) := by
  unfold act
  exact (lin q).contDiff.add contDiff_const

lemma surf_emb {M : Type} [TopologicalSpace M] [ChartedSpace Coordinates M]
    {e : M → Ambient} (he : SurfaceEmbedding e) {q : P} (hq : Function.Injective (lin q)) :
    SurfaceEmbedding (act q ∘ e) := by
  obtain ⟨h1, h2, h3⟩ := he
  refine ⟨?_, ?_, ?_⟩
  · have hl : IsEmbedding (lin q) :=
      (LinearMap.isClosedEmbedding_of_injective (f := (lin q).toLinearMap)
        (LinearMap.ker_eq_bot.mpr hq)).isEmbedding
    have ht : IsEmbedding (fun y : A => y + q.1) := (Homeomorph.addRight q.1).isEmbedding
    exact (ht.comp hl).comp h1
  · intro p
    exact (act_smooth q).comp_contDiffOn (h2 p)
  · intro p x hx
    have hd : DifferentiableAt ℝ (e ∘ (chartAt Coordinates p).symm) x :=
      ((h2 p).contDiffAt ((chartAt Coordinates p).open_target.mem_nhds hx)).differentiableAt
        (by simp)
    have ha : HasFDerivAt (act q) (lin q) (e ((chartAt Coordinates p).symm x)) :=
      (lin q).hasFDerivAt.add_const _
    have := (ha.comp x hd.hasFDerivAt).fderiv
    change Function.Injective (fderiv ℝ (act q ∘ (e ∘ (chartAt Coordinates p).symm)) x)
    rw [this]
    exact hq.comp (h3 p x hx)

lemma isotopy {M : Type} [TopologicalSpace M] [ChartedSpace Coordinates M]
    (e : M → Ambient) (he : SurfaceEmbedding e) (p : P) (hp : ‖p.2‖ < 1) :
    SmoothIsotopy e (fun t => act (t • p) ∘ e) := by
  refine ⟨?_, ?_, ?_⟩
  · funext y
    simp [act, lin]
  · intro t ht
    apply surf_emb he
    apply lin_inj
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg p.2]
  · intro q
    have hg := he.2.1 q
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × Coordinates => e ((chartAt Coordinates q).symm z.2))
        (Icc (0 : ℝ) 1 ×ˢ (chartAt Coordinates q).target) :=
      hg.comp contDiff_snd.contDiffOn (fun z hz => hz.2)
    have : (fun z : ℝ × Coordinates => (act (z.1 • p) ∘ e) ((chartAt Coordinates q).symm z.2))
        = fun z => e ((chartAt Coordinates q).symm z.2) + z.1 • p.2 (e ((chartAt Coordinates q).symm z.2)) + z.1 • p.1 := by
      funext z
      simp [act, lin]
    rw [this]
    refine (h2.add ?_).add (contDiff_fst.smul contDiff_const).contDiffOn
    exact contDiffOn_fst.smul (p.2.contDiff.comp_contDiffOn h2)

variable {e : C → A} {h : A → ℝ} {x : C} {p : P}
lemma smoothG (he : ContDiffAt ℝ ∞ e x) (hh : AmbientMorse h) (p : P) :
    ContDiffAt ℝ 1 (grad e h) (x,p) := by
  have H : ContDiff ℝ 1 (fderiv ℝ h) := hh.1.fderiv_right (by exact WithTop.coe_le_coe.mpr le_top)
  have E : ContDiffAt ℝ 1 (fderiv ℝ e) x := he.fderiv_right (by exact WithTop.coe_le_coe.mpr le_top)
  have El : ContDiffAt ℝ 1 (fun z : C × P => e z.1) (x,p) :=
    (he.of_le (by simp)).comp _ contDiffAt_fst
  unfold grad act lin
  apply ContDiffAt.clm_comp
  · apply H.contDiffAt.comp
    exact ContDiffAt.add (ContDiffAt.clm_apply (by fun_prop) El) (by fun_prop)
  · exact ContDiffAt.clm_comp (by fun_prop) (E.comp _ contDiffAt_fst)

lemma variation (he : ContDiffAt ℝ ∞ e x) (hh : AmbientMorse h) (p q : P) (w : C) :
    fderiv ℝ (grad e h) (x,p) (0,q) w =
      fderiv ℝ h (act p (e x)) (q.2 (fderiv ℝ e x w)) +
      fderiv ℝ (fderiv ℝ h) (act p (e x)) (q.2 (e x) + q.1) (lin p (fderiv ℝ e x w)) := by
  let ev := ContinuousLinearMap.apply ℝ ℝ w
  have H : ContDiff ℝ 1 (fderiv ℝ h) := hh.1.fderiv_right (by exact WithTop.coe_le_coe.mpr le_top)
  have hl := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ A) p).add hasFDerivAt_snd
  have ha := (hl.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (e x) p)).add hasFDerivAt_fst
  have hb := hl.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (fderiv ℝ e x w) p)
  have hd := ((H.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp p ha).clm_apply hb
  have hg := ev.hasFDerivAt.comp p (((smoothG he hh p).differentiableAt one_ne_zero).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_right x p))
  have eq := DFunLike.congr_fun (hg.unique hd) q
  simpa [ev, act, lin] using eq

lemma submersion (he : ContDiffAt ℝ ∞ e x) (hi : Function.Injective (fderiv ℝ e x))
    (hh : AmbientMorse h) (hp : Function.Injective (lin p)) :
    Function.Surjective (fderiv ℝ (grad e h) (x,p)) := by
  apply onto
  intro w hw
  have H (q : P) := (variation he hh p q w).symm.trans (hw (0,q))
  by_cases hz : fderiv ℝ h (act p (e x)) = 0
  · apply (injective_iff_map_eq_zero _).mp hi
    apply (injective_iff_map_eq_zero _).mp hp
    apply hh.2 _ hz
    intro v
    simpa using H (v,0)
  · by_contra hn
    have hn' : fderiv ℝ e x w ≠ 0 := fun hw' => hn ((injective_iff_map_eq_zero _).mp hi w hw')
    obtain ⟨i,hi'⟩ : ∃ i, fderiv ℝ e x w i ≠ 0 := by
      by_contra! hzero
      exact hn' (funext hzero)
    apply hz
    ext v
    let B : A →L[ℝ] A := (ContinuousLinearMap.proj i).smulRight v
    have ht := H (-B (e x), B)
    simpa [B, smul_eq_mul, hi'] using ht

lemma grad_eq (he : ContDiffAt ℝ ∞ e x) (hh : AmbientMorse h) (p : P) :
    fderiv ℝ (h ∘ act p ∘ e) x = grad e h (x,p) := by
  have ha : HasFDerivAt (act p) (lin p) (e x) := (lin p).hasFDerivAt.add_const _
  exact ((hh.1.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp x
    (ha.comp x (he.differentiableAt (by simp)).hasFDerivAt)).fderiv

def bad (e : C → A) (h : A → ℝ) (s : Set C) : Set (C × P) :=
  {z | z.1 ∈ s ∧ Function.Injective (lin z.2) ∧ ¬ MorseAt (h ∘ act z.2 ∘ e) z.1}
lemma bad_null [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    {s : Set C} (hs : IsOpen s)
    (he : ContDiffOn ℝ ∞ e s) (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ e x))
    (hh : AmbientMorse h) : μ (Prod.snd '' bad e h s) = 0 := by
  apply globalNull μ (ContinuousLinearMap.snd ℝ C P) (grad e h) (bad e h s)
    (by simp only [finrank_prod, dimD])
  rintro ⟨x,p⟩ ⟨hx,hp,hn⟩
  change x ∈ s at hx
  have hx' := he.contDiffAt (hs.mem_nhds hx)
  have hc := smoothG hx' hh p
  change ¬ MorseAt (h ∘ act p ∘ e) x at hn
  unfold MorseAt at hn
  rw [Classical.not_imp] at hn
  refine ⟨hc, (grad_eq hx' hh p).symm.trans hn.1, submersion hx' (hi x hx) hh hp, ?_⟩
  let L := (fderiv ℝ (grad e h) (x,p)).comp (ContinuousLinearMap.inl ℝ C P)
  have hd : HasFDerivAt (fderiv ℝ (h ∘ act p ∘ e)) L x := by
    apply ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x p)).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx] with y hy
    exact grad_eq (he.contDiffAt (hs.mem_nhds hy)) hh p
  have hnL : ¬ Function.Injective L := by
    intro hL
    have ho := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      dimD.symm (f := L.toLinearMap)).mp hL
    apply hn.2
    intro w hw
    rw [hd.fderiv] at hw
    ext i
    obtain ⟨v,hv⟩ := ho (ContinuousLinearMap.proj i)
    change L v = _ at hv
    have ht := hw v
    rw [hv] at ht
    exact ht
  rw [injective_iff_map_eq_zero] at hnL
  push Not at hnL
  obtain ⟨v,hv,hne⟩ := hnL
  exact ⟨(v,0), fun h0 => hne (congrArg Prod.fst h0), hv,rfl⟩

lemma goodP {M : Type} [TopologicalSpace M] [CompactSpace M] [ChartedSpace Coordinates M]
    (e : M → Ambient) (he : SurfaceEmbedding e) (h : Ambient → ℝ) (hh : AmbientMorse h) :
    ∃ p : P, ‖p.2‖ < 1 ∧ SurfaceMorse (h ∘ (act p ∘ e)) := by
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun q : M => (chartAt Coordinates q).source) (fun q => (chartAt Coordinates q).open_source)
    (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩)
  letI : MeasurableSpace P := borel P
  haveI : BorelSpace P := ⟨rfl⟩
  let μ : Measure P := Measure.addHaar
  let N := ⋃ q ∈ T, Prod.snd '' bad (e ∘ (chartAt Coordinates q).symm) h (chartAt Coordinates q).target
  have hN : μ N = 0 := by
    apply (measure_biUnion_null_iff T.countable_toSet).2
    intro q _
    exact bad_null μ (chartAt Coordinates q).open_target (he.2.1 q)
      (fun x hx => he.2.2 q x hx) hh
  have hpos : 0 < μ (Metric.ball 0 1) := Metric.measure_ball_pos μ 0 one_pos
  obtain ⟨p, hp1, hpN⟩ : ∃ p, p ∈ Metric.ball (0 : P) 1 ∧ p ∉ N := by
    by_contra! hc
    have := measure_mono_null (fun x hx => hc x hx) hN
    rw [this] at hpos
    exact lt_irrefl _ hpos
  have hp2 : ‖p.2‖ < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hp1
    exact lt_of_le_of_lt (norm_snd_le p) hp1
  refine ⟨p, hp2, ?_, ?_⟩
  · intro q
    exact hh.1.comp_contDiffOn ((act_smooth p).comp_contDiffOn (he.2.1 q))
  · intro x
    obtain ⟨q, hqT, hxq⟩ := mem_iUnion₂.1 (hT (mem_univ x))
    refine ⟨q, hxq, ?_⟩
    by_contra hn
    apply hpN
    refine mem_iUnion₂.2 ⟨q, hqT, ⟨(chartAt Coordinates q x, p), ⟨?_, lin_inj hp2, hn⟩, rfl⟩⟩
    exact (chartAt Coordinates q).map_source hxq

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_398277.main := by
  intro M _ _ _ _ e he h hh
  obtain ⟨p, hp, hm⟩ := goodP e he h hh
  refine ⟨fun t => act (t • p) ∘ e, isotopy e he p hp, ?_⟩
  simpa using hm
