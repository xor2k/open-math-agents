import OMAStatements.S_mo_242605

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_242605.main := by
  intro p n k t _ hk hkn hpow
  let smallChoices := (Ioo 0 t).powersetCard (n - k + 1)
  let restChoices := (Ioo 0 p).powersetCard (k - 1)
  let pairs := smallChoices ×ˢ restChoices
  let join : Finset ℕ × Finset ℕ → Finset ℕ := fun (a, b) => a ∪ b
  have hcover : S_mo_242605.selections p n k ⊆ pairs.image join := by
    intro s hs
    obtain ⟨hs_mem, _, hprod⟩ := mem_filter.mp hs
    obtain ⟨hs_sub, hs_card⟩ := mem_powersetCard.mp hs_mem
    -- A k-element subset of entries at least t would have product at least p.
    have hlarge : (s.filter (t ≤ ·)).card < k := by
      by_contra! h
      obtain ⟨u, hu, huc⟩ := exists_subset_card_eq h
      have hu_mem : u ∈ s.powersetCard k :=
        mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _), huc⟩
      have hbound : t ^ k ≤ ∏ x ∈ u, x := by
        rw [← huc, ← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx => (mem_filter.mp (hu hx)).2)
      exact (hprod u hu_mem).not_ge (hpow.trans hbound)
    have hsplit := card_filter_add_card_filter_not (s := s) (p := (t ≤ ·))
    have hsmall : n - k + 1 ≤ (s.filter (fun x => ¬ t ≤ x)).card := by omega
    obtain ⟨a, ha, hac⟩ := exists_subset_card_eq hsmall
    have ha_sub : a ⊆ s := ha.trans (filter_subset _ _)
    have ha_mem : a ∈ smallChoices := by
      refine mem_powersetCard.mpr ⟨?_, hac⟩
      intro x hx
      exact mem_Ioo.mpr ⟨(mem_Ioo.mp (hs_sub (ha_sub hx))).1,
        lt_of_not_ge (mem_filter.mp (ha hx)).2⟩
    have hb_mem : s \ a ∈ restChoices := by
      refine mem_powersetCard.mpr ⟨(sdiff_subset : s \ a ⊆ s).trans hs_sub, ?_⟩
      rw [card_sdiff_of_subset ha_sub, hs_card, hac]
      omega
    exact mem_image.mpr ⟨(a, s \ a), mem_product.mpr ⟨ha_mem, hb_mem⟩,
      union_sdiff_of_subset ha_sub⟩
  calc
    _ ≤ (pairs.image join).card := card_le_card hcover
    _ ≤ pairs.card := card_image_le
    _ = _ := by simp [pairs, smallChoices, restChoices]
