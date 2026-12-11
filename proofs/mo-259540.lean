import OMAStatements.S_mo_259540

theorem OMA.solution : type_of% @OMA.S_mo_259540.main := by
  intro N _ k σ
  classical
  refine ⟨(Finset.univ.powersetCard k) \ (Finset.univ.image (OMA.S_mo_259540.window σ k)),
    ?_, ?_, ?_⟩
  · intro s hs
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hs).1).2
  · intro j hj
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · have h1 : ((Finset.univ : Finset (Fin N)).powersetCard k).card = N.choose k := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.image (OMA.S_mo_259540.window σ k)).card ≤ N := by
      calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
        _ = N := by rw [Finset.card_univ, Fintype.card_fin]
    have h3 : ((Finset.univ : Finset (Fin N)).powersetCard k).card ≤
        ((Finset.univ.powersetCard k) \ (Finset.univ.image (OMA.S_mo_259540.window σ k))).card
          + (Finset.univ.image (OMA.S_mo_259540.window σ k)).card := by
      first
        | exact Finset.le_card_sdiff_add_card
        | exact Finset.card_le_card_sdiff_add_card
        | (rw [Finset.card_sdiff_add_card]; exact Finset.card_le_card Finset.subset_union_left)
    omega
