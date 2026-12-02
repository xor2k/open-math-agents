import OMAStatements.S_mo_451314
import Mathlib

open Set

namespace XB
theorem supProp (L : Type) [CompleteBooleanAlgebra L]
    (hccc : ∀ A : Set L, (⊥ : L) ∉ A → A.PairwiseDisjoint id → A.Countable) (S : Set L) :
    ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
  classical
  let P : Set (Set L) := {T | T ⊆ {x | x ≠ ⊥ ∧ ∃ s ∈ S, x ≤ s} ∧ T.PairwiseDisjoint id}
  obtain ⟨M, hM⟩ := zorn_subset P (by
    intro c hcP hc
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_sUnion.1 hx
      exact (hcP ht).1 hxt
    · exact (hc.pairwiseDisjoint_sUnion id).2 (fun s hs => (hcP hs).2))
  have hMP : M ∈ P := hM.1
  have hMc : M.Countable := hccc M (fun h => (hMP.1 h).1 rfl) hMP.2
  let g : L → L := fun x => if h : (∃ s ∈ S, x ≤ s) then Classical.choose h else x
  have hg : ∀ x ∈ M, g x ∈ S ∧ x ≤ g x := by
    intro x hx
    have h : ∃ s ∈ S, x ≤ s := (hMP.1 hx).2
    simp only [g, dif_pos h]
    exact Classical.choose_spec h
  refine ⟨g '' M, ?_, hMc.image g, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg x hx).1
  · apply le_antisymm
    · apply sSup_le_sSup
      rintro _ ⟨x, hx, rfl⟩
      exact (hg x hx).1
    · apply sSup_le
      intro s hs
      by_contra hns
      set y := s ⊓ (sSup (g '' M))ᶜ with hy
      have hyne : y ≠ ⊥ := by
        intro h
        exact hns (disjoint_compl_right_iff.1 (disjoint_iff.2 h))
      have hdis : ∀ x ∈ M, Disjoint y x := by
        intro x hx
        have hx' : x ≤ sSup (g '' M) := le_trans (hg x hx).2 (le_sSup ⟨x, hx, rfl⟩)
        exact Disjoint.mono_left inf_le_right (disjoint_compl_left.mono_right hx')
      have hyM : y ∉ M := by
        intro h
        exact hyne ((hdis y h).eq_bot_of_le le_rfl)
      have hins : insert y M ∈ P := by
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases hz with rfl | hz
          · exact ⟨hyne, s, hs, inf_le_left⟩
          · exact hMP.1 hz
        · exact hMP.2.insert (fun j hj _ => hdis j hj)
      exact hyM (hM.2 hins (subset_insert y M) (mem_insert y M))
end XB

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  intro L _
  constructor
  · intro h A hbot hdisj
    obtain ⟨C, hCA, hCc, hCs⟩ := (h A).1
    apply hCc.mono
    intro a ha
    by_contra haC
    have hd : Disjoint a (sSup C) := by
      rw [disjoint_sSup_iff]
      intro b hb
      exact hdisj ha (hCA hb) (fun e => haC (e ▸ hb))
    have hle : a ≤ sSup C := hCs ▸ le_sSup ha
    exact hbot (hd.eq_bot_of_le hle ▸ ha)
  · intro hccc S
    refine ⟨XB.supProp L hccc S, ?_⟩
    obtain ⟨C, hCS, hCc, hCs⟩ := XB.supProp L hccc (compl '' S)
    refine ⟨compl '' C, ?_, hCc.image _, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hCS hc
      simpa using hs
    · rw [← compl_sSup', hCs, compl_sSup', image_image]
      simp
