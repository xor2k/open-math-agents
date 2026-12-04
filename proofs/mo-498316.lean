import OMAStatements.S_mo_498316

open OMA.S_mo_498316

theorem OMA.solution : type_of% @OMA.S_mo_498316.main := by
  classical
  intro α ι C hclosed hfinite
  let B : Set (α × α → ℝ) := {K | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1}
  have hB : IsCompact B := by
    exact isCompact_pi_infinite (fun _ => isCompact_Icc)
  by_contra h
  have hcover : B ⊆ ⋃ i, (C i)ᶜ := by
    intro K hK
    by_contra hKcover
    apply h
    refine ⟨K, hK, fun i => ?_⟩
    by_contra hi
    exact hKcover (Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨u, hu⟩ :=
    hB.elim_finite_subcover (fun i => (C i)ᶜ) (fun i => (hclosed i).isOpen_compl) hcover
  obtain ⟨K, hKB, hKC⟩ := hfinite u
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu hKB)
  obtain ⟨hiu, hiC⟩ := Set.mem_iUnion.mp hi
  exact hiC (Set.mem_iInter.mp (Set.mem_iInter.mp hKC i) hiu)
