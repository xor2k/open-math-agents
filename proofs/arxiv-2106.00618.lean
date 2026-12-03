import OMAStatements.S_arxiv_2106_00618

open OMA.S_arxiv_2106_00618
open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  classical
  intro S hS
  constructor
  · rintro ⟨A, hA, hDisjoint⟩
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro u
    have hOpen : IsOpen {v : S | A u ∈ v.val.val} := by
      have hOpenFree :=
        (ultrafilter_isOpen_basic (A u)).preimage_val
          (s := {v : Ultrafilter ℕ | ∀ n : ℕ, v ≠ pure n})
      exact hOpenFree.preimage_val (s := S)
    have hEq : {v : S | A u ∈ v.val.val} = {u} := by
      apply Set.ext
      intro v
      change A u ∈ v.val.val ↔ v ∈ ({u} : Set S)
      rw [Set.mem_singleton_iff]
      constructor
      · intro hv
        by_contra hvu
        have hInter : A v ∩ A u ∈ (v.val.val : Filter ℕ) :=
          Filter.inter_mem (hA v) hv
        obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem (f := v.val.val) hInter
        exact (Set.disjoint_left.mp (hDisjoint hvu)) hn.1 hn.2
      · intro hv
        subst v
        exact hA u
    rw [hEq] at hOpen
    exact hOpen
  · intro hDiscrete
    have hFreeBasis := isTopologicalBasis_subtype
      (ultrafilterBasis_is_basis (α := ℕ)) (fun v => ∀ n : ℕ, v ≠ pure n)
    have hBasis := isTopologicalBasis_subtype hFreeBasis
      (fun v : FreeUltrafilter => v ∈ S)
    have hIsolating : ∀ u : S, ∃ B : Set ℕ,
        B ∈ u.val.val ∧ ∀ v : S, v ≠ u → B ∉ v.val.val := by
      intro u
      have hOpen : IsOpen ({u} : Set S) :=
        discreteTopology_iff_isOpen_singleton.mp hDiscrete u
      obtain ⟨U, hU, hu, hSub⟩ :=
        hBasis.exists_subset_of_mem_open (Set.mem_singleton u) hOpen
      obtain ⟨V, hV, rfl⟩ := hU
      obtain ⟨W, hW, rfl⟩ := hV
      change W ∈ Set.range (fun B : Set ℕ => {v : Ultrafilter ℕ | B ∈ v}) at hW
      obtain ⟨B, rfl⟩ := hW
      refine ⟨B, hu, ?_⟩
      intro v hv hmem
      have hSingleton : v ∈ ({u} : Set S) := hSub (a := v) hmem
      exact hv (Set.mem_singleton_iff.mp hSingleton)
    choose B hB hAvoid using hIsolating
    obtain ⟨index, hIndex⟩ := Set.countable_iff_exists_injective.mp hS
    let earlier (u : S) : Set S := {v | index v < index u}
    have hFinite (u : S) : (earlier u).Finite :=
      Set.Finite.preimage_embedding ⟨index, hIndex⟩ (Set.finite_lt_nat (index u))
    let A (u : S) : Set ℕ := B u ∩ (⋂ v ∈ earlier u, (B v)ᶜ)
    refine ⟨A, ?_, ?_⟩
    · intro u
      have hInter : (⋂ v ∈ earlier u, (B v)ᶜ) ∈ (u.val.val : Filter ℕ) := by
        apply (Filter.biInter_mem (s := fun v => (B v)ᶜ) (hFinite u)).mpr
        intro v hv
        have hlt : index v < index u := hv
        have hne : u ≠ v := fun h => (ne_of_lt hlt) (congrArg index h.symm)
        exact (u.val.val.mem_or_compl_mem (B v)).resolve_left (hAvoid v u hne)
      exact Filter.inter_mem (hB u) hInter
    · have hOrdered {u v : S} (hlt : index u < index v) : Disjoint (A u) (A v) := by
        apply Set.disjoint_left.mpr
        intro n hu hv
        have hn : n ∈ ⋂ w ∈ earlier v, (B w)ᶜ := hv.2
        have hNot : n ∈ (B u)ᶜ := (Set.mem_iInter₂.mp hn) u hlt
        exact hNot hu.1
      intro u v huv
      have hne : index u ≠ index v := fun h => huv (hIndex h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hOrdered hlt
      · exact (hOrdered hgt).symm
