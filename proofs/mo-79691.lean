import OMAStatements.S_mo_79691

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace OMA.P_mo_79691

open OMA.S_mo_79691

private lemma dense_sup_eq {α : Type*} [TopologicalSpace α] {D : Set α}
    (hD : Dense D) {f : α → ℝ} (hf : Continuous f) {x : α}
    (hx : ∀ y, f y ≤ f x) : (⨆ y : D, f y) = f x := by
  have hd : DenseRange (fun y : D => (y : α)) := by simpa [DenseRange] using hD
  have : Nonempty α := ⟨x⟩
  have : Nonempty D := hd.nonempty
  have hb : BddAbove (range (fun y : D => f y)) := ⟨f x, by
    rintro - ⟨y, rfl⟩
    exact hx y⟩
  refine le_antisymm (ciSup_le fun y => hx y) ?_
  exact hd.induction_on (p := fun y => f y ≤ ⨆ z : D, f z) x
    (isClosed_le hf continuous_const) (fun y => le_ciSup hb y)

private lemma ae_add_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hXY : IndepFun Y X P) [NullSingletonClass (P.map X)]
    (k : ℝ) : ∀ᵐ ω ∂P, Y ω + X ω ≠ k := by
  let S : Set (ℝ × ℝ) := {p | p.1 + p.2 = k}
  have hS : MeasurableSet S := measurableSet_eq_fun
    (measurable_fst.add measurable_snd) measurable_const
  have hprod : (P.map Y).prod (P.map X) S = 0 := by
    rw [Measure.prod_apply hS]
    have h (y : ℝ) : Prod.mk y ⁻¹' S = {k - y} := by
      ext x
      change y + x = k ↔ x = k - y
      constructor <;> intro H <;> linarith
    simp [h]
  rw [ae_iff]
  push Not
  change P ((fun ω => (Y ω, X ω)) ⁻¹' S) = 0
  rw [← Measure.map_apply_of_aemeasurable (hY.prodMk hX) hS,
    hXY.map_prod_eq_prod_map_map hY hX]
  exact hprod

-- The maximum is the Gaussian value at the left endpoint plus an independent
-- supremum of increments.
private lemma ae_no_maximum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (k : ℝ) {a b : ℝ≥0} (ha : 0 < a) :
    ∀ᵐ ω ∂P, ¬ ∃ t ∈ Icc a b, B t ω = k ∧ ∀ s ∈ Icc a b, B s ω ≤ k := by
  classical
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc a b)
  have : Countable D := hDc.to_subtype
  let F : (ℝ≥0 → ℝ) → ℝ := fun x => ⨆ t : D, x ((t.1 : ℝ≥0) - a)
  have hF : Measurable F := Measurable.iSup fun t => measurable_pi_apply _
  let Y : Ω → ℝ := F ∘ fun ω t => B (a + t) ω - B a ω
  have hY : AEMeasurable Y P :=
    AEMeasurable.iSup fun t : D =>
      (hB.aemeasurable (a + ((t.1 : ℝ≥0) - a))).sub (hB.aemeasurable a)
  have hYB : IndepFun Y (B a) P :=
    (hB.indepFun_shift a).comp hF (measurable_pi_apply (⟨a, by simp⟩ : Iic a))
  have : NullSingletonClass (P.map (B a)) := by
    rw [(hB.hasLaw_eval a).map_eq]
    exact nullSingletonClass_gaussianReal ha.ne'
  filter_upwards [hB.cont, ae_add_ne (hB.aemeasurable a) hY hYB k] with ω hc hneq
  rintro ⟨t, ht, htk, hmax⟩
  apply hneq
  have hm := dense_sup_eq hD
    (f := fun s : Icc a b => B s ω - B a ω)
    ((hc.comp continuous_subtype_val).sub continuous_const) (x := ⟨t, ht⟩)
    (fun s => sub_le_sub_right (htk ▸ hmax s s.property) _)
  have hYval : Y ω = k - B a ω := by
    rw [← htk, ← hm]
    change (⨆ s : D, B (a + ((s.1 : ℝ≥0) - a)) ω - B a ω) =
      (⨆ s : D, B s ω - B a ω)
    congr 1
    funext s
    rw [add_tsub_cancel_of_le s.1.property.1]
  linarith

private lemma ae_cross {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (k : ℝ) :
    ∀ᵐ ω ∂P, ∀ t > 0, B t ω = k → ∀ u > t, ∃ s ≤ u, k < B s ω := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  have hinterval := ae_all_iff.2 (fun a : D => ae_all_iff.2 (fun b : D =>
    show ∀ᵐ ω ∂P, 0 < (a : ℝ≥0) →
      ¬ ∃ t ∈ Icc (a : ℝ≥0) (b : ℝ≥0), B t ω = k ∧
        ∀ s ∈ Icc (a : ℝ≥0) (b : ℝ≥0), B s ω ≤ k from by
          by_cases ha : 0 < (a : ℝ≥0)
          · exact (ae_no_maximum hB k (b := b) ha).mono fun _ h _ => h
          · exact Eventually.of_forall fun _ h => (ha h).elim))
  filter_upwards [hinterval] with ω hω t ht htk u hu
  by_contra! h
  obtain ⟨a, ha, haD⟩ := hD.inter_open_nonempty (Ioo 0 t) isOpen_Ioo (nonempty_Ioo.mpr ht)
  obtain ⟨b, hb, hbD⟩ := hD.inter_open_nonempty (Ioo t u) isOpen_Ioo (nonempty_Ioo.mpr hu)
  exact hω ⟨a, haD⟩ ⟨b, hbD⟩ ha.1
    ⟨t, ⟨ha.2.le, hb.1.le⟩, htk, fun s hs => h s (hs.2.trans hb.2.le)⟩

private lemma compact_Iic (T : ℝ≥0) : IsCompact (Iic T) := by
  convert isCompact_Icc (a := (0 : ℝ≥0)) (b := T) using 1
  ext t
  simp

-- The horizon belongs to the set so that its least element is defined even
-- when the path does not hit the level by that time.
private noncomputable def firstHit (f : ℝ≥0 → ℝ) (k : ℝ) (T : ℝ≥0) : ℝ≥0 :=
  sInf (insert T (Iic T ∩ f ⁻¹' {k}))

private lemma firstHit_least {f : ℝ≥0 → ℝ} (hf : Continuous f) (k : ℝ) (T : ℝ≥0) :
    IsLeast (insert T (Iic T ∩ f ⁻¹' {k})) (firstHit f k T) :=
  (show IsClosed ({T} ∪ (Iic T ∩ f ⁻¹' {k})) from
    isClosed_singleton.union (isClosed_Iic.inter (isClosed_singleton.preimage hf))).isLeast_csInf
    ⟨T, mem_insert T _⟩ (OrderBot.bddBelow _)

private lemma stopped_eq_eval {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (T : ℝ≥0)
    (ω : Ω) (hc : Continuous (X · ω)) {t : ℝ≥0} (ht : t ≤ T) :
    stoppedAt X k t ω = X (min t (firstHit (X · ω) k T)) ω := by
  classical
  let τ := firstHit (X · ω) k T
  have hτ := firstHit_least hc k T
  change stoppedAt X k t ω = X (min t τ) ω
  by_cases hh : ∃ s ≤ t, X s ω = k
  · obtain ⟨s, hs, hsk⟩ := hh
    have hτs : τ ≤ s := hτ.2 (mem_insert_of_mem _ ⟨hs.trans ht, hsk⟩)
    rw [stoppedAt, if_pos ⟨s, hs, hsk⟩, min_eq_right (hτs.trans hs)]
    rcases mem_insert_iff.mp hτ.1 with hτT | hτhit
    · change τ = T at hτT
      have hτeq : τ = s := le_antisymm hτs (by rw [hτT]; exact hs.trans ht)
      rw [hτeq, hsk]
    · exact hτhit.2.symm
  · rw [stoppedAt, if_neg hh, min_eq_left]
    by_contra! hlt
    rcases mem_insert_iff.mp hτ.1 with hτT | hτhit
    · change τ = T at hτT
      exact hlt.not_ge (by rw [hτT]; exact ht)
    · exact hh ⟨τ, hlt.le, hτhit.2⟩

private lemma exists_hit_of_le {f : ℝ≥0 → ℝ} (hf : Continuous f) {k : ℝ}
    (h0 : f 0 ≤ k) {s : ℝ≥0} (hs : k ≤ f s) : ∃ t ≤ s, f t = k := by
  obtain ⟨t, ht, htk⟩ := intermediate_value_Icc (zero_le (a := s)) hf.continuousOn ⟨h0, hs⟩
  exact ⟨t, ht.2, htk⟩

private lemma tendsto_firstHit {f : ℝ≥0 → ℝ} {g : ℕ → ℝ≥0 → ℝ}
    {k : ℝ} (hk : 0 < k) {T : ℝ≥0}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) (hf0 : f 0 = 0)
    (hg0 : ∀ i, g i 0 = 0)
    (hcross : ∀ t > 0, f t = k → ∀ u > t, ∃ s ≤ u, k < f s)
    (hu : TendstoUniformlyOn g f atTop (Iic T)) :
    Tendsto (fun i => firstHit (g i) k T) atTop (𝓝 (firstHit f k T)) := by
  let τ := firstHit f k T
  have hτ := firstHit_least hf k T
  have hτT : τ ≤ T := hτ.2 (mem_insert T _)
  have hτg i := firstHit_least (hg i) k T
  rw [Metric.tendstoUniformlyOn_iff] at hu
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- Before the first hit the compact initial segment has a positive gap from the level.
    have haT : a < T := ha.trans_le hτT
    obtain ⟨s, hsa, hs⟩ := (compact_Iic a).exists_isMinOn
      (show (Iic a).Nonempty from ⟨a, by simp⟩)
      (f := fun t => |f t - k|) (hf.sub continuous_const).abs.continuousOn
    have hsgap : 0 < |f s - k| := by
      rw [abs_pos, sub_ne_zero]
      intro hsk
      exact (hτ.2 (mem_insert_of_mem _ ⟨hsa.trans haT.le, hsk⟩)).not_gt (hsa.trans_lt ha)
    filter_upwards [hu _ hsgap] with i hi
    by_contra! hia
    rcases mem_insert_iff.mp (hτg i).1 with hiT | hihit
    · exact haT.not_ge (hiT ▸ hia)
    · have hi' := hi (firstHit (g i) k T) hihit.1
      have hmin : |f s - k| ≤ |f (firstHit (g i) k T) - k| := hs hia
      rw [Real.dist_eq, show g i (firstHit (g i) k T) = k from hihit.2] at hi'
      exact (not_lt_of_ge hmin) hi'
  · -- A strict crossing before the upper bound persists under uniform perturbations.
    by_cases hbT : T < b
    · exact Eventually.of_forall fun i => ((hτg i).2 (mem_insert T _)).trans_lt hbT
    obtain ⟨hτmem, hτk⟩ := mem_insert_iff.mp hτ.1 |>.resolve_left
      (fun he => hbT (he ▸ hb))
    change f τ = k at hτk
    have hτpos : 0 < τ := by
      by_contra! h
      have h0 := le_antisymm h (zero_le (a := τ))
      have hzero : f τ = 0 := by rw [h0, hf0]
      exact hk.ne' (hτk.symm.trans hzero)
    obtain ⟨c, hτc, hcb⟩ := exists_between hb
    obtain ⟨s, hsc, hs⟩ := hcross τ hτpos hτk c hτc
    have hsT : s ≤ T := hsc.trans (hcb.le.trans (le_of_not_gt hbT))
    filter_upwards [hu (f s - k) (sub_pos.mpr hs)] with i hi
    have hi' := hi s hsT
    rw [Real.dist_eq] at hi'
    have hsk : k ≤ g i s := by
      have := (abs_lt.mp hi').2
      linarith
    obtain ⟨t, hts, htk⟩ := exists_hit_of_le (hg i) (by rw [hg0]; exact hk.le) hsk
    exact ((hτg i).2 (mem_insert_of_mem _ ⟨hts.trans hsT, htk⟩)).trans_lt
      ((hts.trans hsc).trans_lt hcb)

private lemma tendstoUniformlyOn_stopped {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    {Bn : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} {k : ℝ} (hk : 0 < k) {T : ℝ≥0}
    (hB : Continuous (B · ω)) (hBn : ∀ i, Continuous (Bn i · ω))
    (hB0 : B 0 ω = 0) (hBn0 : ∀ i, Bn i 0 ω = 0)
    (hcross : ∀ t > 0, B t ω = k → ∀ u > t, ∃ s ≤ u, k < B s ω)
    (hu : TendstoUniformlyOn (fun i t => Bn i t ω) (B · ω) atTop (Iic T)) :
    TendstoUniformlyOn (fun i t => stoppedAt (Bn i) k t ω) (stoppedAt B k · ω)
      atTop (Iic T) := by
  let τ := firstHit (B · ω) k T
  let τn (i : ℕ) := firstHit (Bn i · ω) k T
  have hτ : Tendsto τn atTop (𝓝 τ) := tendsto_firstHit hk hB hBn hB0 hBn0 hcross hu
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hm⟩ :=
    Metric.uniformContinuousOn_iff.mp ((compact_Iic T).uniformContinuousOn_of_continuous
      hB.continuousOn) (ε / 2) hhalf
  filter_upwards [hu (ε / 2) hhalf, (Metric.tendsto_nhds.mp hτ) δ hδ] with i hi hti t ht
  change t ≤ T at ht
  rw [stopped_eq_eval _ _ T _ (hBn i) ht, stopped_eq_eval _ _ T _ hB ht]
  have hi' := hi (min t (τn i)) ((min_le_left _ _).trans ht)
  have hmin : dist (min t (τn i)) (min t τ) ≤ dist (τn i) τ := by
    simpa [NNReal.dist_eq, Real.dist_eq, NNReal.coe_min] using
      ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).const_min (t : ℝ)).dist_le_mul
        (τn i : ℝ) (τ : ℝ)
  have hm' := hm (min t (τn i)) ((min_le_left _ _).trans ht)
    (min t τ) ((min_le_left _ _).trans ht) (hmin.trans_lt hti)
  rw [dist_comm] at hm'
  exact (dist_triangle _ (B (min t (τn i)) ω) _).trans_lt (by linarith)

private lemma sup_eq_of_max {α : Type*} (f : α → ℝ) (x : α) (hx : ∀ y, f y ≤ f x) :
    (⨆ y, f y) = f x := by
  have : Nonempty α := ⟨x⟩
  have hb : BddAbove (range f) := ⟨f x, by
    rintro - ⟨y, rfl⟩
    exact hx y⟩
  exact le_antisymm (ciSup_le hx) (le_ciSup hb x)

private lemma aemeasurable_compact_sup {α Ω : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [CompactSpace α] [Nonempty α]
    [MeasurableSpace Ω] {P : Measure Ω} {X : α → Ω → ℝ}
    (hm : ∀ t, AEMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    AEMeasurable (fun ω => ⨆ t, X t ω) P := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense α
  have : Countable D := hDc.to_subtype
  refine (AEMeasurable.iSup fun t : D => hm t).congr ?_
  filter_upwards [hc] with ω hω
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hω.continuousOn
  have hmax : ∀ y, X y ω ≤ X x ω := fun y => hx (mem_univ y)
  exact (dense_sup_eq hD hω hmax).trans (sup_eq_of_max (X · ω) x hmax).symm

private lemma aemeasurable_stopped {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {k : ℝ} (hk : 0 < k) (t : ℝ≥0) : AEMeasurable (stoppedAt B k t) P := by
  classical
  have : CompactSpace (Iic t) := isCompact_iff_compactSpace.mp (compact_Iic t)
  have : Nonempty (Iic t) := ⟨⟨t, by simp⟩⟩
  let M : Ω → ℝ := fun ω => ⨆ s : Iic t, B s ω
  have hM : AEMeasurable M P :=
    aemeasurable_compact_sup (fun s : Iic t => hB.aemeasurable s)
      (hB.cont.mono fun ω hc => hc.comp continuous_subtype_val)
  have hBt := hB.aemeasurable t
  have hm : Measurable (fun ω => if k ≤ hM.mk M ω then k else hBt.mk (B t) ω) :=
    Measurable.ite (measurableSet_le measurable_const hM.measurable_mk)
      measurable_const hBt.measurable_mk
  refine hm.aemeasurable.congr ?_
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, hM.ae_eq_mk, hBt.ae_eq_mk]
    with ω hc h0 hMeq hBeq
  obtain ⟨s, hs, hmax⟩ := (compact_Iic t).exists_isMaxOn
    (show (Iic t).Nonempty from ⟨t, by simp⟩) hc.continuousOn
  have hMv : M ω = B s ω := sup_eq_of_max (fun v : Iic t => B v ω) ⟨s, hs⟩
    (fun v => hmax v.property)
  have hhit : (∃ v ≤ t, B v ω = k) ↔ k ≤ B s ω := by
    constructor
    · rintro ⟨v, hv, hvk⟩
      exact hvk ▸ hmax hv
    · intro hks
      obtain ⟨v, hv, hvk⟩ := exists_hit_of_le hc (h0.trans_le hk.le) hks
      exact ⟨v, hv.trans hs, hvk⟩
  simp only [stoppedAt, ← hMeq, hMv, ← hBeq, hhit]

private lemma continuousOn_stopped {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {k : ℝ}
    {ω : Ω} (hc : Continuous (X · ω)) (T : ℝ≥0) :
    ContinuousOn (stoppedAt X k · ω) (Iic T) := by
  refine (hc.comp
    (continuous_id.min (continuous_const (y := firstHit (X · ω) k T)))).continuousOn.congr ?_
  exact fun t ht => stopped_eq_eval X k T ω hc ht

-- Clipping guarantees a bounded supremum on every sample path.
private noncomputable def uniformGap (T : ℝ≥0) (f g : ℝ≥0 → ℝ) : ℝ :=
  ⨆ t : Iic T, min 1 (dist (f t) (g t))

private lemma bounded_gap (T : ℝ≥0) (f g : ℝ≥0 → ℝ) :
    BddAbove (range (fun t : Iic T => min 1 (dist (f t) (g t)))) := by
  refine ⟨1, ?_⟩
  rintro - ⟨t, rfl⟩
  exact min_le_left _ _

private lemma uniformGap_nonneg (T : ℝ≥0) (f g : ℝ≥0 → ℝ) :
    0 ≤ uniformGap T f g :=
  (le_min zero_le_one dist_nonneg).trans (le_ciSup (bounded_gap T f g) ⟨T, by simp⟩)

private lemma lt_uniformGap_iff {T : ℝ≥0} {f g : ℝ≥0 → ℝ} {r : ℝ} (hr : r < 1) :
    r < uniformGap T f g ↔ ∃ t ≤ T, r < dist (f t) (g t) := by
  have : Nonempty (Iic T) := ⟨⟨T, by simp⟩⟩
  constructor
  · intro h
    by_contra! h'
    exact h.not_ge (ciSup_le fun t : Iic T => (min_le_right _ _).trans (h' t t.property))
  · rintro ⟨t, ht, h⟩
    exact (lt_min hr h).trans_le (le_ciSup (bounded_gap T f g) ⟨t, ht⟩)

private lemma tendsto_uniformGap_iff {g : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    Tendsto (fun n => uniformGap T (g n) f) atTop (𝓝 0) ↔
      TendstoUniformlyOn g f atTop (Iic T) := by
  rw [Metric.tendsto_nhds, Metric.tendstoUniformlyOn_iff]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (uniformGap_nonneg ..)]
  constructor
  · intro h ε hε
    let r := min (ε / 2) (1 / 2)
    have hr : 0 < r := lt_min (by positivity) (by norm_num)
    have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
    filter_upwards [h r hr] with n hn t ht
    have hd : dist (g n t) (f t) ≤ r := le_of_not_gt fun hlt =>
      hn.not_gt ((lt_uniformGap_iff hr1).2 ⟨t, ht, hlt⟩)
    simpa only [Real.dist_eq, abs_sub_comm] using hd.trans_lt hrε
  · intro h ε hε
    have : Nonempty (Iic T) := ⟨⟨T, by simp⟩⟩
    filter_upwards [h (ε / 2) (by positivity)] with n hn
    refine lt_of_le_of_lt (b := ε / 2) (ciSup_le fun t : Iic T => ?_) (by linarith)
    have hd : dist (g n t) (f t) < ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hn t t.property
    exact (min_le_right _ _).trans hd.le

private lemma tendstoInMeasure_gap_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    TendstoInMeasure P (fun n ω => uniformGap T (X n · ω) (Y · ω)) atTop (fun _ => 0) ↔
      ∀ ε > 0, Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |X n t ω - Y t ω|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (uniformGap_nonneg ..)]
  constructor <;> intro h ε hε
  all_goals
    let r := min (ε / 2) (1 / 2)
    have hr : 0 < r := lt_min (by positivity) (by norm_num)
    have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
    refine tendsto_const_nhds.squeeze (h r hr) (fun _ => zero_le) fun n => measure_mono ?_
  · rintro ω ⟨t, ht, hlt⟩
    exact ((lt_uniformGap_iff hr1).2 ⟨t, ht, hrε.trans (by simpa [Real.dist_eq] using hlt)⟩).le
  · intro ω hω
    simpa only [mem_ofPred_eq, Real.dist_eq] using
      (lt_uniformGap_iff hr1).1 (hrε.trans_le hω)

private lemma aemeasurable_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} (T : ℝ≥0)
    (hX : ∀ t, AEMeasurable (X t) P) (hY : ∀ t, AEMeasurable (Y t) P)
    (hXc : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Iic T))
    (hYc : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Iic T)) :
    AEMeasurable (fun ω => uniformGap T (X · ω) (Y · ω)) P := by
  have : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (compact_Iic T)
  have : Nonempty (Iic T) := ⟨⟨T, by simp⟩⟩
  refine aemeasurable_compact_sup (fun t : Iic T =>
    aemeasurable_const.min ((hX t).dist (hY t))) ?_
  filter_upwards [hXc, hYc] with ω hxc hyc
  exact continuous_const.min ((continuousOn_iff_continuous_domRestrict.mp hxc).dist
    (continuousOn_iff_continuous_domRestrict.mp hyc))

private lemma stop_ucp_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {Bn : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBn : ∀ n, IsBrownianReal (Bn n) P)
    {k : ℝ} (hk : 0 < k) {T : ℝ≥0}
    (hu : ∀ ε > 0,
      Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |Bn n t ω - B t ω|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => P {ω | ∃ t ≤ T,
      ε < |stoppedAt (Bn n) k t ω - stoppedAt B k t ω|}) atTop (𝓝 0) := by
  apply (tendstoInMeasure_gap_iff P (fun n => stoppedAt (Bn n) k) (stoppedAt B k) T).1
  have hm n := aemeasurable_gap T (aemeasurable_stopped (hBn n) hk) (aemeasurable_stopped hB hk)
    ((hBn n).cont.mono fun ω hc => continuousOn_stopped hc T)
    (hB.cont.mono fun ω hc => continuousOn_stopped hc T)
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).2 ?_
  intro ns hns
  have h := (tendstoInMeasure_gap_iff P Bn B T).2 hu
  obtain ⟨ms, hms, hAE⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hAE, hB.cont, ae_all_iff.2 (fun n => (hBn n).cont),
      hB.eval_zero_ae_eq_zero, ae_all_iff.2 (fun n => (hBn n).eval_zero_ae_eq_zero),
      ae_cross hB k] with ω hω hBc hBnc hB0 hBn0 hcross
  exact (tendsto_uniformGap_iff T).2
    (tendstoUniformlyOn_stopped hk hBc (fun i => hBnc (ns (ms i)))
      hB0 (fun i => hBn0 (ns (ms i))) hcross ((tendsto_uniformGap_iff T).1 hω))

private lemma stopped_neg {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (t : ℝ≥0) (ω : Ω) :
    stoppedAt (-X) (-k) t ω = -stoppedAt X k t ω := by
  classical
  simp only [stoppedAt, Pi.neg_apply, neg_inj]
  split <;> rfl

end OMA.P_mo_79691

open OMA.P_mo_79691 OMA.S_mo_79691

theorem OMA.solution : type_of% @OMA.S_mo_79691.main := by
  intro Ω _ P _ B Bn k hB hBn hu T
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have hh := stop_ucp_of_pos hB.neg (fun n => (hBn n).neg) (neg_pos.mpr hneg) (T := T)
        (by
          intro r hr
          simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hu T r hr)
    simpa only [stopped_neg, neg_sub_neg, abs_sub_comm] using hh
  · intro ε hε
    have hz (n : ℕ) : P {ω | ∃ t ≤ T,
        ε < |stoppedAt (Bn n) 0 t ω - stoppedAt B 0 t ω|} = 0 := by
      have hgood : ∀ᵐ ω ∂P, ¬ ∃ t ≤ T, ε < |stoppedAt (Bn n) 0 t ω - stoppedAt B 0 t ω| := by
        filter_upwards [hB.eval_zero_ae_eq_zero, (hBn n).eval_zero_ae_eq_zero] with ω h0 hn0
        rintro ⟨t, _, ht⟩
        have hhit : ∃ s ≤ t, B s ω = 0 := ⟨0, zero_le, h0⟩
        have hnhit : ∃ s ≤ t, Bn n s ω = 0 := ⟨0, zero_le, hn0⟩
        exact hε.not_gt (by simpa only [stoppedAt, if_pos hhit, if_pos hnhit, sub_self, abs_zero]
          using ht)
      simpa using ae_iff.mp hgood
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · exact stop_ucp_of_pos hB hBn hpos (hu T)
