import OMAStatements.S_mo_206075
import Mathlib

namespace OMA_Helpers

open Submodule

theorem ext_chain {k V : Type} [Field k] [AddCommGroup V] [Module k V] (s : Set V)
    (hs : LinearIndepOn k id s) (G : ℕ → Submodule k V) (hG : Monotone G) :
    ∀ m : ℕ, ∃ t : Set V, s ⊆ t ∧ t ⊆ s ∪ (G m : Set V) ∧ LinearIndepOn k id t ∧
      ∀ i ≤ m, (G i : Set V) ⊆ span k (s ∪ (t ∩ (G i : Set V))) := by
  intro m
  induction m with
  | zero =>
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ :=
      exists_linearIndepOn_extension hs (Set.subset_union_left : s ⊆ s ∪ (G 0 : Set V))
    simp only [Set.image_id] at hb3
    refine ⟨b, hb2, hb1, hb4, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    intro x hx
    have : b ⊆ s ∪ (b ∩ (G 0 : Set V)) := fun y hy => by
      rcases hb1 hy with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hy, h⟩
    exact span_mono this (hb3 (Or.inr hx))
  | succ m ih =>
    obtain ⟨t, ht1, ht2, ht3, ht4⟩ := ih
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ :=
      exists_linearIndepOn_extension ht3 (Set.subset_union_left : t ⊆ t ∪ (G (m+1) : Set V))
    simp only [Set.image_id] at hb3
    have hsub : b ⊆ s ∪ (G (m+1) : Set V) := fun y hy => by
      rcases hb1 hy with h | h
      · rcases ht2 h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (hG (Nat.le_succ m) h')
      · exact Or.inr h
    refine ⟨b, ht1.trans hb2, hsub, hb4, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (m+1) with h | h
    · refine (ht4 i (by omega)).trans (span_mono ?_)
      exact Set.union_subset_union_right _ (Set.inter_subset_inter_left _ hb2)
    · obtain rfl : i = m+1 := by omega
      intro x hx
      have : b ⊆ s ∪ (b ∩ (G (m+1) : Set V)) := fun y hy => by
        rcases hsub hy with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩
      exact span_mono this (hb3 (Or.inr hx))

end OMA_Helpers

open Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_206075.main := by
  intro k V W _ _ _ _ _ f F n hF hFn
  obtain ⟨B, -, hB2, hB3, hB4⟩ := OMA_Helpers.ext_chain (∅ : Set V) (linearIndepOn_empty k id)
    (fun i => LinearMap.ker f ⊓ F i) (fun a b h => inf_le_inf_left _ (hF h)) n
  simp only [Set.empty_union] at hB2 hB4
  have hBK : B ⊆ LinearMap.ker f := fun x hx => (mem_inf.mp (hB2 hx)).1
  have hBi : ∀ i ≤ n, span k (B ∩ (F i : Set V)) = LinearMap.ker f ⊓ F i := by
    intro i hi
    apply le_antisymm
    · rw [span_le]; intro x hx; exact mem_inf.mpr ⟨hBK hx.1, hx.2⟩
    · intro x hx
      exact span_mono (Set.inter_subset_inter_right _ (fun y hy => (mem_inf.mp hy).2)) (hB4 i hi hx)
  have hBspan : span k B = LinearMap.ker f := by
    apply le_antisymm (span_le.mpr hBK)
    intro x hx
    have : x ∈ LinearMap.ker f ⊓ F n := mem_inf.mpr ⟨hx, by rw [hFn]; trivial⟩
    rw [← hBi n le_rfl] at this
    exact span_mono Set.inter_subset_left this
  obtain ⟨T, hT1, -, hT3, hT4⟩ := OMA_Helpers.ext_chain B hB3 F hF n
  have hTi : ∀ i ≤ n, span k (T ∩ (F i : Set V)) = F i := by
    intro i hi
    apply le_antisymm
    · rw [span_le]; exact Set.inter_subset_right
    · intro x hx
      have h1 : x ∈ span k (B ∪ (T ∩ (F i : Set V))) := hT4 i hi hx
      rw [span_union, mem_sup] at h1
      obtain ⟨b, hb, c, hc, rfl⟩ := h1
      have hcF : c ∈ F i := span_le.mpr Set.inter_subset_right hc
      have hbF : b ∈ F i := by simpa using (F i).sub_mem hx hcF
      have hbK : b ∈ LinearMap.ker f ⊓ F i := mem_inf.mpr ⟨hBspan ▸ hb, hbF⟩
      rw [← hBi i hi] at hbK
      exact add_mem (span_mono (Set.inter_subset_inter_left _ hT1) hbK) hc
  refine ⟨B, T, hT1, hT3, hBspan, ?_, fun i hi => ⟨hBi i hi, hTi i hi⟩⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ F n := by rw [hFn]; trivial
  rw [← hTi n le_rfl] at hx
  exact span_mono Set.inter_subset_left hx
