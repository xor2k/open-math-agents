import OMAStatements.S_mo_471104

open Filter OMA.S_mo_471104
open scoped SetRel Uniformity

namespace OMA.P_mo_471104

-- adapted from `forward` in proofs/mo-227170.lean
private theorem chain_of_entourage {X I : Type*} {Y : I → Type*}
    {U : ∀ i, UniformSpace (Y i)} {f : ∀ i, Y i → X} [UniformSpace X]
    (hf : ∀ i, @UniformContinuous (Y i) X (U i) ‹_› (f i))
    {R : SetRel X X} (hR : R ∈ 𝓤 X) :
    ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R := by
  obtain ⟨S, hS, hSsymm, hSR⟩ := symm_of_uniformity hR
  let T := {s : SetRel X X // s ∈ 𝓤 X ∧ s.IsSymm}
  choose next hnext hnextSymm hnextSq using
    (fun s : T => comp_symm_mem_uniformity_sets s.2.1)
  let D : ℕ → T := Nat.rec ⟨S, hS, hSsymm⟩ fun _ s => ⟨next s, hnext s, hnextSymm s⟩
  refine ⟨fun n => (D n).1, ⟨?_, ?_, fun n => hnextSq (D n), ?_⟩, hSR⟩
  · exact fun n x => refl_mem_uniformity (D n).2.1
  · intro n x y hxy
    have : SetRel.IsSymm (D n).1 := (D n).2.2
    exact SetRel.symm _ hxy
  · intro n i
    exact mem_map.mp (hf i (D n).2.1)

-- adapted from `backward` in proofs/mo-227170.lean
private theorem pseudometric_of_chain {X I : Type*} {Y : I → Type*}
    {U : ∀ i, UniformSpace (Y i)} {f : ∀ i, Y i → X}
    {E : ℕ → SetRel X X} (hE : IsEntourageChain U f E) :
    ∃ d : PseudoMetricSpace X, ∀ R : SetRel X X,
      R ∈ @uniformity X d.toUniformSpace ↔ ∃ n, E n ⊆ R := by
  obtain ⟨hdiag, hsymm, hsq, -⟩ := hE
  have hanti : Antitone E := by
    apply antitone_nat_of_succ_le
    rintro n ⟨x, y⟩ hxy
    exact hsq n ⟨y, hxy, hdiag (n + 1) y⟩
  let B : FilterBasis (X × X) :=
    { sets := Set.range E
      nonempty := ⟨E 0, 0, rfl⟩
      inter_sets := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨E (max m n), ⟨_, rfl⟩,
          Set.subset_inter (hanti (le_max_left _ _)) (hanti (le_max_right _ _))⟩ }
  let core : UniformSpace.Core X := UniformSpace.Core.mkOfBasis B
    (by
      rintro _ ⟨n, rfl⟩ x
      exact hdiag n x)
    (by
      rintro _ ⟨n, rfl⟩
      refine ⟨E n, ⟨n, rfl⟩, ?_⟩
      rintro ⟨x, y⟩ hxy
      exact hsymm n x y hxy)
    (by
      rintro _ ⟨n, rfl⟩
      exact ⟨E (n + 1), ⟨n + 1, rfl⟩, hsq n⟩)
  let W : UniformSpace X := UniformSpace.ofCore core
  have hB : (𝓤 X).HasBasis (fun _ : ℕ => True) E := by
    refine ⟨fun R => ?_⟩
    change R ∈ B.filter ↔ _
    rw [B.mem_filter_iff]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hn⟩
      exact ⟨n, trivial, hn⟩
    · rintro ⟨n, -, hn⟩
      exact ⟨E n, ⟨n, rfl⟩, hn⟩
  have : IsCountablyGenerated (𝓤 X) := hB.isCountablyGenerated
  obtain ⟨d, hd⟩ := UniformSpace.metrizable_uniformity X
  refine ⟨d, fun R => ?_⟩
  rw [hd]
  simpa only [true_and] using (hB.mem_iff (t := R))

end OMA.P_mo_471104

open OMA.P_mo_471104

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := by
  intro X I Y U f
  -- Generate the uniformity by the pseudometrics for which every map is uniformly continuous.
  let P := {d : PseudoMetricSpace X // ∀ i, @UniformContinuous (Y i) X (U i)
    d.toUniformSpace (f i)}
  let V : UniformSpace X := ⨅ d : P, d.1.toUniformSpace
  have hV (i : I) : @UniformContinuous (Y i) X (U i) V (f i) :=
    uniformContinuous_iInf_rng.mpr fun d => d.2 i
  have of_chain {R : SetRel X X}
      (h : ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R) :
      R ∈ @uniformity X V := by
    obtain ⟨E, hE, hER⟩ := h
    obtain ⟨d, hd⟩ := pseudometric_of_chain hE
    have hdUC (i : I) : @UniformContinuous (Y i) X (U i) d.toUniformSpace (f i) := by
      intro S hS
      obtain ⟨n, hn⟩ := (hd S).mp hS
      exact mem_of_superset (hE.2.2.2 n i) (Set.preimage_mono hn)
    change R ∈ @uniformity X (⨅ d : P, d.1.toUniformSpace)
    rw [iInf_uniformity]
    exact mem_iInf_of_mem (⟨d, hdUC⟩ : P) ((hd R).mpr ⟨0, hER⟩)
  refine ⟨V, hV, ?_, fun R => ⟨chain_of_entourage hV, of_chain⟩⟩
  intro W hW R hR
  exact of_chain (chain_of_entourage hW hR)
