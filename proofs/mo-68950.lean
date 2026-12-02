import OMAStatements.S_mo_68950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68950.main := by
  intro K V _ _ _
  let independentSets : Set (Set V) := {s | LinearIndepOn K id s}
  have chainBound (c : Set (Set V)) (hc : c ⊆ independentSets)
      (hchain : IsChain (· ⊆ ·) c) :
      ∃ u ∈ independentSets, ∀ s ∈ c, s ⊆ u := by
    refine ⟨⋃₀ c, linearIndepOn_sUnion_of_directed hchain.directedOn (fun s hs => hc hs), ?_⟩
    exact fun s hs => Set.subset_sUnion_of_mem hs
  obtain ⟨s, hs⟩ := zorn_subset independentSets chainBound
  have hind : LinearIndepOn K id s := hs.1
  have hspan : ⊤ ≤ Submodule.span K s := by
    intro x _
    by_contra hx
    have hinsert : insert x s ∈ independentSets := hind.id_insert hx
    exact hx (Submodule.subset_span (hs.mem_of_prop_insert hinsert))
  refine ⟨s, ⟨Module.Basis.mk (v := (Subtype.val : s → V)) hind ?_⟩⟩
  rwa [Subtype.range_val]
