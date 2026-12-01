import OMAStatements.S_mo_251196
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Maps.Proper.Basic

open Filter Function Set OMA.S_mo_251196

theorem OMA.solution : type_of% @OMA.S_mo_251196.main := by
  intro f hf x hfinite
  let s := forwardLimit f x
  let u := fun n : ℕ ↦ f^[n] x
  have hs (y : Circle) : y ∈ s ↔ MapClusterPt y atTop u :=
    mem_omegaLimit_singleton_iff_mapClusterPt _ _ x y
  have hu (n : ℕ) : u (n + 1) = f (u n) := iterate_succ_apply' f n x
  -- The sequence of images under f is the same orbit with its first term removed.
  have hshift (y : Circle) : MapClusterPt y atTop (f ∘ u) ↔ y ∈ s := by
    rw [show f ∘ u = u ∘ (fun n : ℕ ↦ n + 1) from funext (fun n ↦ (hu n).symm),
      mapClusterPt_comp, map_add_atTop_eq_nat, hs]
  have hmaps : MapsTo f s s := fun {y} hy ↦
    (hshift (f y)).mp (((hs y).mp hy).continuousAt_comp hf.continuousAt)
  have hsurj : SurjOn f s s := by
    intro y hy
    have h : MapClusterPt y (map u atTop) f := mapClusterPt_comp.mp ((hshift y).mpr hy)
    obtain ⟨z, hz, hzcluster⟩ := hf.isProperMap.clusterPt_of_mapClusterPt h
    exact ⟨z, (hs z).mpr hzcluster, hz⟩
  obtain ⟨a, ha⟩ : s.Nonempty := nonempty_omegaLimit _ _ _ (singleton_nonempty x)
  let g : s → s := hmaps.restrict f s s
  have hg : Surjective g := by
    intro y
    obtain ⟨z, hz, hzy⟩ := hsurj y.property
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  have : Finite s := hfinite
  obtain ⟨p, hp, hperiod⟩ := mem_periodicPts.mp
    ((Finite.injective_iff_surjective.mpr hg).mem_periodicPts (⟨a, ha⟩ : s))
  refine ⟨a, p, hp, ?_, ?_⟩
  · simpa only [g, MapsTo.coe_iterate_restrict] using congrArg Subtype.val hperiod.eq
  let A := range (fun n : ℕ ↦ f^[n] a)
  have haA : a ∈ A := ⟨0, rfl⟩
  have hA : A ⊆ s := by
    rintro _ ⟨n, rfl⟩
    exact hmaps.iterate n ha
  have hfa : MapsTo f A A := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, iterate_succ_apply' f n a⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_finite (hfinite.subset hA)
      (hfinite.subset (sdiff_subset : s \ A ⊆ s)) disjoint_sdiff_right
  -- A late iterate near A must stay near A at its next step.
  have hcover : s ⊆ (U ∩ f ⁻¹' U) ∪ V := by
    intro y hy
    by_cases h : y ∈ A
    · exact Or.inl ⟨hAU h, hAU (hfa h)⟩
    · exact Or.inr (hBV ⟨hy, h⟩)
  have hev : ∀ᶠ n in atTop, u n ∈ (U ∩ f ⁻¹' U) ∪ V := by
    filter_upwards [eventually_mapsTo_of_isOpen_of_omegaLimit_subset atTop
      (fun n : ℕ ↦ f^[n]) {x} ((hU.inter (hU.preimage hf)).union hV) hcover] with n hn
    exact hn (mem_singleton x)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨n, hn, hnU⟩ :=
    frequently_atTop.mp (((hs a).mp ha).frequently (hU.mem_nhds (hAU haA))) N
  have htail : ∀ m ≥ n, u m ∈ U := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hnU
    | succ k hk ih =>
      rw [hu k]
      rcases hN k (hn.trans hk) with h | h
      · exact h.2
      · exact (Set.disjoint_left.mp hUV ih h).elim
  refine subset_antisymm ?_ hA
  intro y hy
  by_contra hyA
  have hyV : y ∈ V := hBV ⟨hy, hyA⟩
  obtain ⟨m, hm, hmV⟩ :=
    frequently_atTop.mp (((hs y).mp hy).frequently (hV.mem_nhds hyV)) n
  exact Set.disjoint_left.mp hUV (htail m hm) hmV
