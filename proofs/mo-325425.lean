import OMAStatements.S_mo_325425
open OMA.S_mo_325425
open Set

lemma OMA.mo325425_frontier {u : Set ℝ} (hu : IsOpen u) :
    IsMeagre (closure u \ u) := by
  apply IsNowhereDense.isMeagre
  have hc : IsClosed (closure u \ u) := isClosed_closure.sdiff hu
  apply hc.isNowhereDense_iff.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxc : x ∈ closure u := (interior_subset hx).1
  obtain ⟨y, hy, hyu⟩ :=
    (mem_closure_iff.mp hxc) _ isOpen_interior hx
  exact (interior_subset hy).2 hyu

lemma OMA.mo325425_baire (s : Set ℝ) (hs : MeasurableSet s) :
    ∃ u : Set ℝ, IsOpen u ∧ IsMeagre (s \ u) ∧ IsMeagre (u \ s) := by
  have he : IsMeagre (∅ : Set ℝ) := by
    apply IsNowhereDense.isMeagre
    change interior (closure (∅ : Set ℝ)) = ∅
    simp
  change MeasurableSpace.GenerateMeasurable {u : Set ℝ | IsOpen u} s at hs
  induction hs with
  | basic u hu =>
      exact ⟨u, hu, by simpa using he, by simpa using he⟩
  | empty =>
      exact ⟨∅, isOpen_empty, by simpa using he, by simpa using he⟩
  | compl s hs ih =>
      obtain ⟨u, hu, hsu, hus⟩ := ih
      refine ⟨(closure u)ᶜ, isClosed_closure.isOpen_compl, ?_, ?_⟩
      · apply (hus.union (OMA.mo325425_frontier hu)).mono
        intro x hx
        have hxc : x ∈ closure u := by simpa using hx.2
        by_cases hxu : x ∈ u
        · exact Or.inl ⟨hxu, hx.1⟩
        · exact Or.inr ⟨hxc, hxu⟩
      · apply hsu.mono
        intro x hx
        exact ⟨by simpa using hx.2, fun h => hx.1 (subset_closure h)⟩
  | iUnion f hf ih =>
      choose u huo hfu huf using ih
      refine ⟨⋃ n, u n, isOpen_iUnion huo, ?_, ?_⟩
      · apply (isMeagre_iUnion hfu).mono
        intro x hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx.1
        exact mem_iUnion.mpr ⟨n, hn, fun h => hx.2 (mem_iUnion.mpr ⟨n, h⟩)⟩
      · apply (isMeagre_iUnion huf).mono
        intro x hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx.1
        exact mem_iUnion.mpr ⟨n, hn, fun h => hx.2 (mem_iUnion.mpr ⟨n, h⟩)⟩

lemma OMA.mo325425_rat_meagre :
    IsMeagre (Set.range ((↑) : ℚ → ℝ)) := by
  rw [← Set.iUnion_singleton_eq_range]
  apply isMeagre_iUnion
  intro r
  apply IsNowhereDense.isMeagre
  rw [isClosed_singleton.isNowhereDense_iff]
  exact interior_singleton (r : ℝ)

lemma OMA.mo325425_rat_hits {u : Set ℝ} (hu : IsOpen u) (hne : u.Nonempty) :
    ∃ x ∈ u, x ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨y, hy⟩ := hne
  have hd : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  exact (mem_closure_iff.mp (hd y)) u hu hy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325425.main) := by
  rintro ⟨t, _, htreg, _, _, hfiner, hbor, hsmall⟩
  let _ : TopologicalSpace ℝ := t
  let _ : CompletelyRegularSpace ℝ := htreg
  have hempty (s : Set ℝ) (ho : IsOpen s) (hm : @IsMeagre ℝ usual s) : s = ∅ := by
    have hd := (hsmall s).2.mpr hm
    change interior (closure s) = ∅ at hd
    exact Set.Subset.antisymm (hd ▸ ho.subset_interior_closure) (empty_subset _)
  let q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hq : @IsMeagre ℝ usual q := OMA.mo325425_rat_meagre
  have hqc : IsClosed q := (hsmall q).1 ((hsmall q).2.mpr hq)
  have hqn : qᶜ.Nonempty := by
    by_contra hn
    have hqu : q = univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      by_contra hy
      exact hn ⟨y, hy⟩
    have h := hempty q (hqu ▸ isOpen_univ) hq
    exact Set.univ_nonempty.ne_empty (hqu ▸ h)
  obtain ⟨x, hx⟩ := hqn
  obtain ⟨v, hvn, hvc, hvq⟩ := exists_mem_nhds_isClosed_subset (hqc.isOpen_compl.mem_nhds hx)
  let r := interior v
  have hro : IsOpen r := isOpen_interior
  have hxr : x ∈ r := mem_interior_iff_mem_nhds.mpr hvn
  have hrq : r ⊆ qᶜ := interior_subset.trans hvq
  have hrreg : interior (closure r) = r :=
    le_antisymm (interior_mono (closure_minimal interior_subset hvc))
      hro.subset_interior_closure
  obtain ⟨u, huo, hru, hur⟩ := OMA.mo325425_baire r (hbor r hrreg)
  have huo' : IsOpen u := hfiner u huo
  have hum : @IsMeagre ℝ usual (u \ closure r) := by
    refine @IsMeagre.mono ℝ usual _ _ ?_ hur
    intro z hz
    exact ⟨hz.1, fun h => hz.2 (subset_closure h)⟩
  have hue : u \ closure r = ∅ := hempty _ (huo'.sdiff isClosed_closure) hum
  have huc : u ⊆ closure r := by
    intro y hy
    by_contra hny
    exact (Set.eq_empty_iff_forall_notMem.mp hue y) ⟨hy, hny⟩
  have hus : u ⊆ r := hrreg ▸ (interior_maximal huc huo')
  have hun : u.Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hre : r = ∅ := hempty r hro (by simpa [he] using hru)
    exact (Set.eq_empty_iff_forall_notMem.mp hre x) hxr
  obtain ⟨y, hyu, hyq⟩ := OMA.mo325425_rat_hits huo hun
  exact hrq (hus hyu) hyq
