import OMAStatements.S_mo_230165

open scoped ContDiff Manifold Topology

theorem OMA.solution : type_of% @OMA.S_mo_230165.main := by
  intro E _ _ M _ _ _ A ℱ f
  constructor
  · rintro ⟨F, ⟨hF, hleaf⟩, _⟩ i
    exact ⟨F, hF.contMDiffOn, fun a x _ => hleaf a x⟩
  · intro h
    choose a ha using fun p => (ℱ.isPartition p).exists
    let F : M → ℝ := fun p => f (a p) ⟨p, ha p⟩
    have hleaf : ∀ b : A, ∀ x : ℱ.leaf b, F x = f b x := by
      rintro b ⟨p, hp⟩
      have e : b = a p := (ℱ.isPartition p).unique hp (ha p)
      subst b
      rfl
    refine ⟨F, ⟨?_, hleaf⟩, ?_⟩
    · intro p
      have hp : p ∈ ⋃ i, ℱ.U i := by rw [ℱ.cover_U]; exact Set.mem_univ p
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      obtain ⟨G, hG, hg⟩ := h i
      have hu := (ℱ.isOpen_U i).mem_nhds hi
      apply (hG.contMDiffAt hu).congr_of_eventuallyEq
      exact Filter.eventually_of_mem hu fun q hq => (hg (a q) ⟨q, ha q⟩ hq).symm
    · rintro G ⟨_, hg⟩
      funext p
      exact hg (a p) ⟨p, ha p⟩
