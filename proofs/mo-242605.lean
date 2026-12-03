import OMAStatements.S_mo_242605
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_242605.main := by
  intro p n k t hp hk hkn hpt
  have hsub : OMA.S_mo_242605.selections p n k ⊆
      (((Ioo 0 t).powersetCard (n - k + 1)) ×ˢ ((Ioo 0 p).powersetCard (k - 1))).image
        (fun x => x.1 ∪ x.2) := by
    intro s hs
    simp only [OMA.S_mo_242605.selections, mem_filter, mem_powersetCard] at hs
    obtain ⟨⟨hsp, hsn⟩, -, hprod⟩ := hs
    have hB : (s.filter (fun x => ¬ x < t)).card ≤ k - 1 := by
      by_contra hc
      obtain ⟨u, hu, huc⟩ := Finset.exists_subset_card_eq (s := s.filter (fun x => ¬ x < t)) (n := k) (by omega)
      have h1 := hprod u ⟨hu.trans (filter_subset _ _), huc⟩
      have h2 : t ^ u.card ≤ ∏ x ∈ u, x := Finset.pow_card_le_prod _ _ _ (by
        intro x hx
        have := (mem_filter.mp (hu hx)).2
        omega)
      rw [huc] at h2
      omega
    have hcard := Finset.card_filter_add_card_filter_not (s := s) (fun x => x < t)
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := s.filter (fun x => x < t)) (n := n - k + 1) (by omega)
    have hAs : A ⊆ s := hA.trans (filter_subset _ _)
    rw [mem_image]
    refine ⟨(A, s \ A), ?_, Finset.union_sdiff_of_subset hAs⟩
    rw [mem_product, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨?_, hAc⟩, ⟨sdiff_subset.trans hsp, ?_⟩⟩
    · intro x hx
      have h1 := (mem_filter.mp (hA hx)).2
      have h2 := mem_Ioo.mp (hsp (hAs hx))
      exact mem_Ioo.mpr ⟨h2.1, h1⟩
    · rw [card_sdiff_of_subset hAs]
      omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := by simp [card_product, card_powersetCard]
