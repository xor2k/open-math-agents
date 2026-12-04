import OMAStatements.S_mo_77036
open OMA.S_mo_77036

open Set MeasureTheory TopologicalSpace

namespace Mo77036

structure Carrier where
  base : ℝ
  level : ℤ

def Open (s : Set Carrier) : Prop :=
  ∃ u : Set ℝ, IsOpen u ∧ ∃ c : Set ℝ, c.Countable ∧
    s ⊆ Carrier.base ⁻¹' u ∧
    ∀ x : Carrier, x.base ∈ u → x.base ∉ c → x ∈ s

instance : TopologicalSpace Carrier where
  IsOpen := Open
  isOpen_univ := by
    exact ⟨univ, isOpen_univ, ∅, countable_empty, by simp, by simp⟩
  isOpen_inter := by
    rintro s t ⟨u, hu, c, hc, hsu, hs⟩ ⟨v, hv, d, hd, htv, ht⟩
    refine ⟨u ∩ v, hu.inter hv, c ∪ d, hc.union hd, ?_, ?_⟩
    · intro x hx
      exact ⟨hsu hx.1, htv hx.2⟩
    · intro x hx hxc
      exact ⟨hs x hx.1 (fun h => hxc (Or.inl h)),
        ht x hx.2 (fun h => hxc (Or.inr h))⟩
  isOpen_sUnion := by
    classical
    intro S hS
    have h (s : S) := hS s s.property
    change ∀ s : S, Open (s : Set Carrier) at h
    choose u hu c hc hsub hmem using h
    obtain ⟨V, hV, hVr, hVU⟩ :=
      isOpen_sUnion_countable (range u) (by rintro _ ⟨i, rfl⟩; exact hu i)
    have hj (v : V) : ∃ i : S, u i = (v : Set ℝ) := hVr v.property
    choose j hj using hj
    let : Countable V := hV.to_subtype
    refine ⟨⋃₀ range u, isOpen_sUnion (by rintro _ ⟨i, rfl⟩; exact hu i),
      ⋃ v : V, c (j v), countable_iUnion (fun v => hc (j v)), ?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨u ⟨s, hs⟩, mem_range_self _, hsub ⟨s, hs⟩ hxs⟩
    · intro x hx hxc
      rw [← hVU] at hx
      obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp hx
      let i := j ⟨v, hv⟩
      have hxi : x.base ∈ u i := by
        change x.base ∈ u (j ⟨v, hv⟩)
        rwa [hj ⟨v, hv⟩]
      exact mem_sUnion.mpr ⟨i, i.property, hmem i x hxi
        (fun he => hxc (mem_iUnion.mpr ⟨⟨v, hv⟩, he⟩))⟩

instance : MeasurableSpace Carrier := borel Carrier

instance : BorelSpace Carrier := ⟨rfl⟩

lemma continuous_base : Continuous Carrier.base := by
  apply continuous_def.mpr
  intro u hu
  exact ⟨u, hu, ∅, countable_empty, Subset.rfl, fun _ hx _ => hx⟩

def shift (x : Carrier) : Carrier := ⟨x.base, x.level + 1⟩

lemma continuous_shift : Continuous shift := by
  apply continuous_def.mpr
  rintro s ⟨u, hu, c, hc, hsub, hmem⟩
  exact ⟨u, hu, c, hc, fun x hx => @hsub (shift x) hx, fun x hx hxc => hmem (shift x) hx hxc⟩

lemma measurable_single (x : Carrier) : MeasurableSet ({x} : Set Carrier) := by
  apply MeasurableSet.of_compl
  apply IsOpen.measurableSet
  exact ⟨univ, isOpen_univ, {x.base}, countable_singleton _, by simp,
    fun y _ hy he => hy (congrArg Carrier.base (mem_singleton_iff.mp he))⟩

def Trace (s : Set Carrier) : Prop :=
  ∃ u : Set ℝ, MeasurableSet u ∧ ∃ c : Set ℝ, c.Countable ∧
    ∀ x : Carrier, x.base ∉ c → (x ∈ s ↔ x.base ∈ u)

abbrev traceSpace : MeasurableSpace Carrier where
  MeasurableSet' := Trace
  measurableSet_empty := by
    exact ⟨∅, MeasurableSet.empty, ∅, countable_empty, by simp⟩
  measurableSet_compl := by
    rintro s ⟨u, hu, c, hc, h⟩
    exact ⟨uᶜ, hu.compl, c, hc, fun x hx => not_congr (h x hx)⟩
  measurableSet_iUnion := by
    classical
    intro s hs
    change ∀ n, Trace (s n) at hs
    choose u hu c hc h using hs
    refine ⟨⋃ n, u n, MeasurableSet.iUnion hu, ⋃ n, c n, countable_iUnion hc, ?_⟩
    intro x hx
    simp only [mem_iUnion]
    exact exists_congr (fun n => h n x (fun he => hx (mem_iUnion.mpr ⟨n, he⟩)))

lemma measurable_trace {s : Set Carrier} (hs : MeasurableSet s) : Trace s := by
  have h : borel Carrier ≤ traceSpace := by
    apply MeasurableSpace.generateFrom_le
    rintro t ⟨u, hu, c, hc, hsub, hmem⟩
    exact ⟨u, hu.measurableSet, c, hc, fun x hx => ⟨fun he => hsub he, fun he => hmem x he hx⟩⟩
  exact h s hs

def sectionAt (n : ℤ) (x : ℝ) : Carrier := ⟨x, n⟩

lemma measurable_sectionAt (n : ℤ) : Measurable (sectionAt n) := by
  intro s hs
  obtain ⟨u, hu, c, hc, h⟩ := measurable_trace hs
  have he : sectionAt n ⁻¹' s = (u \ c) ∪ ((sectionAt n ⁻¹' s) ∩ c) := by
    ext x
    by_cases hx : x ∈ c
    · simp [hx]
    · have h' := h (sectionAt n x) hx
      simpa [hx, sectionAt] using h'
  rw [he]
  exact (hu.diff hc.measurableSet).union
    (hc.mono inter_subset_right).measurableSet

lemma exists_invariantProb :
    ∃ μ : Measure Carrier, IsProbabilityMeasure μ ∧ MeasurePreserving shift μ μ := by
  let ρ : Measure ℝ := volume.restrict (Icc 0 1)
  let μ : Measure Carrier := Measure.map (sectionAt 0) ρ
  refine ⟨μ, ?_, ?_⟩
  · constructor
    change (Measure.map (sectionAt 0) ρ) univ = 1
    rw [Measure.map_apply (measurable_sectionAt 0) MeasurableSet.univ]
    simp [ρ, Real.volume_Icc]
  · refine ⟨continuous_shift.measurable, ?_⟩
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply continuous_shift.measurable hs]
    change (Measure.map (sectionAt 0) ρ) (shift ⁻¹' s) = (Measure.map (sectionAt 0) ρ) s
    rw [Measure.map_apply (measurable_sectionAt 0) (continuous_shift.measurable hs),
      Measure.map_apply (measurable_sectionAt 0) hs]
    obtain ⟨u, hu, c, hc, h⟩ := measurable_trace hs
    apply measure_congr
    apply ae_iff.mpr
    have hnull : ρ c = 0 := by
      change (volume.restrict (Icc (0 : ℝ) 1)) c = 0
      rw [Measure.restrict_apply hc.measurableSet]
      exact measure_mono_null inter_subset_left (hc.measure_zero volume)
    apply measure_mono_null _ hnull
    intro x hx
    by_contra hxc
    exact hx (propext ((h (shift (sectionAt 0 x)) hxc).trans (h (sectionAt 0 x) hxc).symm))

lemma zero_fiber {ν : Measure Carrier} [IsProbabilityMeasure ν]
    (hp : MeasurePreserving shift ν ν) (r : ℝ) :
    ν (Carrier.base ⁻¹' ({r} : Set ℝ)) = 0 := by
  let A (n : ℤ) : Set Carrier := {sectionAt n r}
  have hm (n : ℤ) : MeasurableSet (A n) := measurable_single _
  have hstep (n : ℤ) : ν (A n) = ν (A (n + 1)) := by
    have hpre : shift ⁻¹' A (n + 1) = A n := by
      ext x
      cases x
      simp [A, shift, sectionAt]
    simpa only [hpre] using hp.measure_preimage (hm (n + 1)).nullMeasurableSet
  have heq (n : ℤ) : ν (A n) = ν (A 0) := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hstep (n : ℤ)).symm.trans ih
    | pred n ih =>
      have he : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
      exact ((hstep (-(n : ℤ) - 1)).trans (by rw [he]; exact ih))
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro m n hmn
    apply disjoint_singleton.mpr
    intro h
    exact hmn (congrArg Carrier.level h)
  have hz : ν (A 0) = 0 := by
    by_contra hn
    have hsum : ν (⋃ n, A n) = ⊤ := by
      rw [measure_iUnion hd hm]
      simpa only [heq] using (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℤ) hn)
    exact measure_ne_top ν _ hsum
  have hf : Carrier.base ⁻¹' ({r} : Set ℝ) = ⋃ n, A n := by
    ext x
    rcases x with ⟨b, k⟩
    simp [A, sectionAt]
    exact eq_comm
  rw [hf]
  exact measure_iUnion_null (fun n => (heq n).trans hz)

lemma ergodic_concentrates {ν : Measure Carrier} [IsProbabilityMeasure ν]
    (he : Ergodic shift ν) :
    ∃ r : ℝ, ∀ᵐ x ∂ν, x.base = r := by
  let p (q : ℚ) : Prop := ∀ᵐ x ∂ν, x.base < (q : ℝ)
  have hcut (q : ℚ) :
      p q ∨ (∀ᵐ x ∂ν, ¬ x.base < (q : ℝ)) := by
    let s : Set Carrier := Carrier.base ⁻¹' Iio (q : ℝ)
    have hm : MeasurableSet s := continuous_base.measurable measurableSet_Iio
    have hi : shift ⁻¹' s = s := rfl
    exact Filter.eventuallyConst_set.mp (he.toPreErgodic.aeconst_set hm hi)
  have hall : ∀ᵐ x ∂ν, ∀ q : ℚ, x.base < (q : ℝ) ↔ p q := by
    apply ae_all_iff.mpr
    intro q
    rcases hcut q with hp | hn
    · filter_upwards [hp] with x hx using iff_of_true hx hp
    · have hnp : ¬ p q := by
        intro hp
        obtain ⟨x, hx, hnx⟩ := (hp.and hn).exists
        exact hnx hx
      filter_upwards [hn] with x hx using iff_of_false hx hnp
  obtain ⟨x, hx⟩ := hall.exists
  refine ⟨x.base, ?_⟩
  filter_upwards [hall] with y hy
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact (not_lt_of_ge hq'.le) ((hy q).mpr ((hx q).mp hq))
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact (not_lt_of_ge hq'.le) ((hx q).mpr ((hy q).mp hq))

lemma no_ergodic : ¬ (∃ ν : Measure Carrier,
    IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν ∧ Ergodic shift ν) := by
  rintro ⟨ν, hν, hp, he⟩
  obtain ⟨r, hr⟩ := ergodic_concentrates he
  have hn : ν {x : Carrier | ¬ x.base = r} = 0 := ae_iff.mp hr
  have hz : ν {x : Carrier | x.base = r} = 0 := zero_fiber hp r
  have hu : (univ : Set Carrier) =
      {x : Carrier | x.base = r} ∪ {x : Carrier | ¬ x.base = r} := by
    ext x
    exact iff_of_true (mem_univ _) (em _)
  have hf := measure_union_null hz hn
  rw [← hu, measure_univ] at hf
  exact one_ne_zero hf

end Mo77036

theorem OMA.solution : type_of% @OMA.S_mo_77036.main := by
  refine ⟨Mo77036.Carrier, inferInstance, Mo77036.shift, Mo77036.continuous_shift, ?_, ?_⟩
  · exact Mo77036.exists_invariantProb
  · exact Mo77036.no_ergodic
