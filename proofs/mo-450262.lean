import OMAStatements.S_mo_450262
import Mathlib

open Set Function TopologicalSpace MeasureTheory Filter
open scoped ENNReal NNReal Topology Cardinal

namespace OMA.Mo450262

/-- An uncountable continuous image of a Polish space contains an injective image of Cantor space. -/
private theorem cantor_injection_of_continuous_range {X Z : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [TopologicalSpace Z] [T2Space Z] {f : X → Z}
    (hf : Continuous f) (hunc : ¬ (range f).Countable) :
    ∃ k : (ℕ → Bool) → X, Injective (f ∘ k) := by
  classical
  let small : Set (Set X) := {U | IsOpen U ∧ (f '' U).Countable}
  let K : Set X := (⋃₀ small)ᶜ
  have hsmall : (f '' (⋃₀ small)).Countable := by
    obtain ⟨T, hTc, hTs, hT⟩ :=
      isOpen_sUnion_countable small (fun U hU => hU.1)
    rw [← hT, image_sUnion]
    exact (hTc.image (image f)).sUnion (by rintro _ ⟨U, hU, rfl⟩; exact (hTs hU).2)
  have hK : K.Nonempty := by
    by_contra! h
    apply hunc
    rw [← image_univ]
    exact hsmall.mono (image_mono (by simpa [K] using h))
  have large (U : Set X) (hU : IsOpen U) (hne : (U ∩ K).Nonempty) :
      ¬ (f '' (U ∩ K)).Countable := by
    intro hc
    have hUs : U ∈ small := ⟨hU, (hc.union hsmall).mono (by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hk : x ∈ K
      · exact Or.inl (mem_image_of_mem f ⟨hx, hk⟩)
      · exact Or.inr (mem_image_of_mem f (by simpa [K] using hk)))⟩
    obtain ⟨x, hx, hk⟩ := hne
    exact hk (mem_sUnion_of_mem hx hUs)
  have shrink (U : Set X) (hu : IsOpen U) (x : X) (hx : x ∈ U) (hk : x ∈ K)
      (ε : ℝ≥0∞) (he : 0 < ε) :
      ∃ V : Set X, (IsOpen V ∧ (V ∩ K).Nonempty) ∧ closure V ⊆ U ∧ Metric.ediam V ≤ ε := by
    obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedEBall.mem_iff.mp (hu.mem_nhds hx)
    let r := min R (ε / 2)
    have hr : 0 < r := lt_min hR (ENNReal.div_pos he.ne' (by simp))
    refine ⟨Metric.eball x r, ⟨Metric.isOpen_eball, ⟨x, Metric.mem_eball_self hr, hk⟩⟩,
      ?_, ?_⟩
    · exact (Metric.isClosed_closedEBall.closure_subset_iff.mpr Metric.eball_subset_closedEBall).trans
        ((Metric.closedEBall_subset_closedEBall (min_le_left _ _)).trans hRU)
    · calc
        _ ≤ 2 * r := Metric.ediam_eball_le
        _ ≤ 2 * (ε / 2) := by gcongr; exact min_le_right _ _
        _ = ε := ENNReal.mul_div_cancel (by norm_num) (by simp)
  have split (U : Set X) (hU : IsOpen U ∧ (U ∩ K).Nonempty)
      (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ V : Bool → Set X,
        (∀ b, (IsOpen (V b) ∧ (V b ∩ K).Nonempty) ∧
          closure (V b) ⊆ U ∧ Metric.ediam (V b) ≤ ε) ∧
        Pairwise (fun b c => Disjoint (f '' V b) (f '' V c)) := by
    have hn : (f '' (U ∩ K)).Nontrivial :=
      not_subsingleton_iff.mp (fun h => large U hU.1 hU.2 h.countable)
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hn
    obtain ⟨A, B, hA, hB, hfx, hfy, hAB⟩ := t2_separation hxy
    obtain ⟨V₀, hV₀, h₀, hd₀⟩ :=
      shrink _ (hU.1.inter (hA.preimage hf)) x ⟨hx.1, hfx⟩ hx.2 ε hε
    obtain ⟨V₁, hV₁, h₁, hd₁⟩ :=
      shrink _ (hU.1.inter (hB.preimage hf)) y ⟨hy.1, hfy⟩ hy.2 ε hε
    refine ⟨fun b => if b then V₁ else V₀, ?_, ?_⟩
    · intro b
      cases b
      · exact ⟨hV₀, h₀.trans inter_subset_left, hd₀⟩
      · exact ⟨hV₁, h₁.trans inter_subset_left, hd₁⟩
    · have hdis : Disjoint (f '' V₀) (f '' V₁) :=
        hAB.mono (image_subset_iff.mpr (subset_closure.trans (h₀.trans inter_subset_right)))
          (image_subset_iff.mpr (subset_closure.trans (h₁.trans inter_subset_right)))
      intro b c hbc
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hbc rfl).elim
  obtain ⟨r, _, hr, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  let P := {U : Set X // IsOpen U ∧ (U ∩ K).Nonempty}
  choose child hchild hdis using fun (U : P) (n : ℕ) => split U U.2 (r n) (hr n).1
  let tree : List Bool → P := List.rec ⟨univ, isOpen_univ, by simpa using hK⟩
    (fun b l U => ⟨child U (l.length + 1) b, (hchild U _ b).1⟩)
  let D : List Bool → Set X := fun l => (tree l).1
  have hanti : CantorScheme.ClosureAntitone D := fun l b => (hchild (tree l) _ b).2.1
  have hdiam : CantorScheme.VanishingDiam D := by
    intro x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    rw [eventually_atTop]
    refine ⟨1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [PiNat.res_succ]
      refine ((hchild (tree (PiNat.res x n)) ((PiNat.res x n).length + 1) (x n)).2.2).trans_eq ?_
      rw [PiNat.res_length]
  have hdom (x : ℕ → Bool) : x ∈ (CantorScheme.inducedMap D).1 := by
    rw [hanti.map_of_vanishingDiam hdiam (fun l => (tree l).2.2.mono inter_subset_left)]
    exact mem_univ x
  let k : (ℕ → Bool) → X := fun x => (CantorScheme.inducedMap D).2 ⟨x, hdom x⟩
  have hmem (x : ℕ → Bool) (n : ℕ) : f (k x) ∈ f '' D (PiNat.res x n) :=
    mem_image_of_mem f (CantorScheme.map_mem ⟨x, hdom x⟩ n)
  refine ⟨k, fun x y hxy => PiNat.res_injective (funext fun n => ?_)⟩
  change f (k x) = f (k y) at hxy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PiNat.res_succ, PiNat.res_succ, ih, List.cons.injEq]
    refine ⟨?_, rfl⟩
    by_contra hne
    have hx := hmem x (n + 1)
    have hy := hmem y (n + 1)
    rw [PiNat.res_succ, ih, hxy] at hx
    rw [PiNat.res_succ] at hy
    exact Set.disjoint_left.mp (hdis (tree (PiNat.res y n)) _ hne) hx hy

private theorem countable_range_of_measurable_preimages {X : Type u}
    [t : TopologicalSpace X] [PolishSpace X] [m : MeasurableSpace X] [b : BorelSpace X]
    {f : X → (ℕ → Bool)} (hf : ∀ s, MeasurableSet (f ⁻¹' s)) : (range f).Countable := by
  by_contra hunc
  have hcard : #{s : Set X // MeasurableSet s} ≤ 𝔠 := by
    have hmgen : m = MeasurableSpace.generateFrom (countableBasis X) :=
      (@BorelSpace.measurable_eq X t m b).trans (isBasis_countableBasis X).borel_eq_generateFrom
    rw [hmgen]
    apply MeasurableSpace.cardinal_measurableSet_le_continuum
    exact (Cardinal.mk_le_aleph0_iff.mpr (countable_countableBasis X).to_subtype).trans
      Cardinal.aleph0_le_continuum
  have hm : Measurable f := fun s _ => hf s
  obtain ⟨t', _, hfc, hp⟩ := hm.exists_continuous
  obtain ⟨k, hk⟩ : ∃ k : (ℕ → Bool) → X, Injective (f ∘ k) := by
    let : TopologicalSpace X := t'
    let : PolishSpace X := hp
    let := TopologicalSpace.upgradeIsCompletelyMetrizable X
    exact cantor_injection_of_continuous_range hfc hunc
  -- Subsets of the Cantor space give distinct Borel subsets of the original space.
  let F (A : Set (ℕ → Bool)) : {s : Set X // MeasurableSet s} :=
    ⟨f ⁻¹' ((f ∘ k) '' A), hf _⟩
  have hF : Injective F := by
    intro A B he
    have h := congrArg (fun s : {s : Set X // MeasurableSet s} => k ⁻¹' s.1) he
    simpa only [F, ← preimage_comp, hk.preimage_image] using h
  have hlift : Cardinal.lift.{u} #(Set (ℕ → Bool)) ≤ #{s : Set X // MeasurableSet s} := by
    simpa using Cardinal.lift_mk_le_lift_mk_of_injective hF
  have hbig : Cardinal.lift.{u} #(Set (ℕ → Bool)) = (2 : Cardinal.{u}) ^ 𝔠 := by
    simp [Cardinal.mk_set]
  rw [hbig] at hlift
  exact (Cardinal.cantor (𝔠 : Cardinal.{u})).not_ge (hlift.trans hcard)

private theorem countable_disjoint_borel_family {X ι : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (U : ι → Set X) (hpair : Pairwise fun i j => Disjoint (U i) (U j))
    (hne : ∀ i, (U i).Nonempty)
    (hU : ∀ I : Set ι, MeasurableSet (⋃ i ∈ I, U i)) : Countable ι := by
  classical
  choose x hx using hne
  obtain ⟨e, _, he⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let label := e ∘ x
  have hl : Injective label := he.comp (by
    intro i j hij
    by_contra h
    exact (Set.disjoint_left.mp (hpair h) (hx i)) (by rw [hij]; exact hx j))
  let defaultLabel : ℕ → Bool := fun _ => false
  let f (y : X) := if h : ∃ i, y ∈ U i then label h.choose else defaultLabel
  have hfU (i : ι) (y : X) (hy : y ∈ U i) : f y = label i := by
    let h : ∃ j, y ∈ U j := ⟨i, hy⟩
    rw [show f y = label h.choose from dif_pos h]
    congr 1
    by_contra hne
    exact Set.disjoint_left.mp (hpair hne) h.choose_spec hy
  have hf (S : Set (ℕ → Bool)) : MeasurableSet (f ⁻¹' S) := by
    have hpre : f ⁻¹' S = (⋃ i ∈ label ⁻¹' S, U i) ∪
        (if defaultLabel ∈ S then (⋃ i, U i)ᶜ else ∅) := by
      ext y
      simp only [mem_preimage, mem_union, mem_iUnion, exists_prop]
      by_cases hy : ∃ i, y ∈ U i
      · obtain ⟨i, hi⟩ := hy
        have hn : y ∉ (if defaultLabel ∈ S then (⋃ j, U j)ᶜ else ∅) := by
          split
          · exact not_not_intro (mem_iUnion.mpr ⟨i, hi⟩)
          · exact notMem_empty y
        rw [hfU i y hi, or_iff_left hn]
        constructor
        · exact fun hs => ⟨i, hs, hi⟩
        · rintro ⟨j, hj, hjy⟩
          rw [← hfU i y hi, hfU j y hjy]
          exact hj
      · have hn : ¬ ∃ i, label i ∈ S ∧ y ∈ U i := fun ⟨i, _, hi⟩ => hy ⟨i, hi⟩
        rw [show f y = defaultLabel from dif_neg hy, or_iff_right hn]
        split <;> simp_all
    rw [hpre]
    apply (hU _).union
    split
    · exact (by simpa using hU univ : MeasurableSet (⋃ i, U i)).compl
    · exact MeasurableSet.empty
  have : Countable (range f) := (countable_range_of_measurable_preimages hf).to_subtype
  let j (i : ι) : range f := ⟨label i, x i, hfU i (x i) (hx i)⟩
  exact Function.Injective.countable (f := j) (fun _ _ h => hl (congrArg Subtype.val h))

private theorem separable_range {X Z : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoEMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {g : X → Z} (hg : Measurable g) : SeparableSpace (range g) := by
  classical
  let f := rangeFactorization g
  have hf {U : Set (range g)} (hu : IsOpen U) : MeasurableSet (f ⁻¹' U) := by
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hu
    exact hg hV.measurableSet
  have net (r : ℝ≥0) (hr : 0 < r) :
      ∃ S : Set (range g), S.Countable ∧ Metric.IsCover r univ S := by
    obtain ⟨S, hS⟩ := zorn_subset {S : Set (range g) | Metric.IsSeparated (r : ℝ≥0∞) S} (by
      intro c hc hch
      refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
      intro x hx y hy hxy
      obtain ⟨A, hAc, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨B, hBc, hyB⟩ := mem_sUnion.mp hy
      rcases hch.total hAc hBc with hAB | hBA
      · exact hc hBc (hAB hxA) hyB hxy
      · exact hc hAc hxA (hBA hyB) hxy)
    have hcover : Metric.IsCover r univ S :=
      Metric.IsCover.of_maximal_isSeparated (by simpa only [subset_univ, true_and, mem_ofPred_eq] using hS)
    let δ : ℝ≥0∞ := (r : ℝ≥0∞) / 2
    have hδ : 0 < δ := ENNReal.div_pos (by exact_mod_cast hr.ne') (by simp)
    have hδ₂ : δ + δ = r := by
      rw [← two_mul, show δ = (r : ℝ≥0∞) / 2 from rfl, ENNReal.mul_div_cancel]
      · norm_num
      · simp
    let U (a : S) := f ⁻¹' Metric.eball a.val δ
    have hpair : Pairwise fun a b => Disjoint (U a) (U b) := by
      intro a b hab
      have h := hS.prop a.property b.property (Subtype.val_injective.ne hab)
      exact (Metric.eball_disjoint (hδ₂ ▸ h.le)).preimage f
    have hne (a : S) : (U a).Nonempty := by
      obtain ⟨x, hx⟩ := a.val.property
      refine ⟨x, ?_⟩
      have hfx : f x = a.val := Subtype.ext hx
      change f x ∈ Metric.eball a.val δ
      rw [hfx]
      exact Metric.mem_eball_self hδ
    have hU (I : Set S) : MeasurableSet (⋃ a ∈ I, U a) := by
      simpa only [U, preimage_iUnion] using
        hf (U := ⋃ a ∈ I, Metric.eball a.val δ) (isOpen_biUnion fun _ _ => Metric.isOpen_eball)
    exact ⟨S, countable_coe_iff.mp (countable_disjoint_borel_family U hpair hne hU), hcover⟩
  let r (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ n
  choose S hSc hS using fun n => net (r n) (by dsimp [r]; positivity)
  refine ⟨⋃ n, S n, countable_iUnion hSc, EMetric.dense_iff.mpr fun x ε hε => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
  have hr : (r n : ℝ≥0∞) < ε := by
    simpa [r, ENNReal.coe_inv, ENNReal.inv_pow] using hn
  obtain ⟨y, hy, hxy⟩ := hS n (mem_univ x)
  exact ⟨y, Metric.mem_eball'.mpr (hxy.trans_lt hr), mem_iUnion.mpr ⟨n, hy⟩⟩

open OMA.S_mo_450262

private noncomputable abbrev variationPseudoEMetric (Y : Type*) [MeasurableSpace Y] :
    PseudoEMetricSpace (ProbabilityMeasure Y) :=
  PseudoEMetricSpace.ofEDist variationDistance
    (by intro a; simp [variationDistance, SignedMeasure.totalVariation_zero])
    (by
      intro a b
      unfold variationDistance
      rw [← neg_sub, SignedMeasure.totalVariation_neg])
    (by
      intro a b c
      let a' := a.toMeasure.toSignedMeasure
      let b' := b.toMeasure.toSignedMeasure
      let c' := c.toMeasure.toSignedMeasure
      change (a' - c').totalVariation univ ≤
        (a' - b').totalVariation univ + (b' - c').totalVariation univ
      have h : a' - c' = (a' - b') + (b' - c') := by abel
      rw [h]
      simp only [SignedMeasure.totalVariation_eq_variation]
      simpa only [Measure.add_apply, MeasurableSet.univ] using
        (VectorMeasure.variation_add_le (μ := a' - b') (ν := b' - c')) univ)

private theorem variationPseudoEMetric_topology (Y : Type*) [MeasurableSpace Y] :
    (variationPseudoEMetric Y).toUniformSpace.toTopologicalSpace = variationTopology Y := by
  let := variationPseudoEMetric Y
  have hball_eq (μ : ProbabilityMeasure Y) (r : ℝ≥0) :
      Metric.eball μ (r : ℝ≥0∞) = {ν | variationDistance μ ν < (r : ℝ≥0∞)} := by
    ext ν
    exact Metric.mem_eball'
  have hopen (μ : ProbabilityMeasure Y) (r : ℝ≥0) (hr : 0 < r) :
      IsOpen[variationTopology Y] (Metric.eball μ (r : ℝ≥0∞)) := by
    exact TopologicalSpace.GenerateOpen.basic _ ⟨μ, r, hr, hball_eq μ r⟩
  apply le_antisymm
  · apply le_generateFrom
    rintro U ⟨μ, r, _, rfl⟩
    rw [← hball_eq]
    exact Metric.isOpen_eball
  · intro U hU
    have hball (x : U) : ∃ r : ℝ≥0, 0 < r ∧ Metric.eball x.val (r : ℝ≥0∞) ⊆ U := by
      obtain ⟨ε, hε, hsub⟩ := EMetric.isOpen_iff.mp hU x x.property
      obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
      exact ⟨r, by exact_mod_cast hr, (Metric.eball_subset_eball hrε.le).trans hsub⟩
    choose r hr hsub using hball
    have hEq : U = ⋃ x : U, Metric.eball x.val (r x : ℝ≥0∞) := by
      refine le_antisymm (fun x hx => ?_) (iUnion_subset hsub)
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_eball_self (by exact_mod_cast hr ⟨x, hx⟩)⟩
    rw [hEq]
    exact @isOpen_iUnion _ _ (variationTopology Y) _ (fun x => hopen x (r x) (hr x))

end OMA.Mo450262

theorem OMA.solution : type_of% @OMA.S_mo_450262.main := by
  intro X Y _ _ _ _ _ _ g hg
  let : MeasurableSpace Y := borel Y
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let := OMA.Mo450262.variationPseudoEMetric Y
  have htop : (inferInstance : TopologicalSpace (ProbabilityMeasure Y)) =
      OMA.S_mo_450262.variationTopology Y := OMA.Mo450262.variationPseudoEMetric_topology Y
  let : MeasurableSpace (ProbabilityMeasure Y) := borel _
  have : BorelSpace (ProbabilityMeasure Y) := ⟨rfl⟩
  have hm := congrArg (@borel (ProbabilityMeasure Y)) htop
  have hgm : Measurable g :=
    (congrArg (fun m => @Measurable X (ProbabilityMeasure Y) (borel X) m g) hm).mpr hg
  exact (congrArg (fun t => @SeparableSpace (range g) (t.induced Subtype.val)) htop).mp
    (OMA.Mo450262.separable_range hgm)
