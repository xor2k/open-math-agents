import OMAStatements.S_mo_136347

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_136347.main := by
  intro C _ _ D _ _ i extend A B
  rintro ⟨e⟩
  let G : C ⥤q Type := { obj := fun _ => Bool, map := fun _ => 𝟙 Bool }
  obtain ⟨F, hF, hG⟩ := extend G
  let _ : PreservesFiniteProducts F := hF
  obtain ⟨eAB⟩ := hG (A ⨯ B)
  obtain ⟨eA⟩ := hG A
  obtain ⟨eB⟩ := hG B
  let productIso := F.mapIso e ≪≫ PreservesLimitPair.iso F (i.obj A) (i.obj B) ≪≫
    Types.binaryProductIso _ _
  let equiv : Bool ≃ Bool × Bool :=
    eAB.symm.trans (productIso.toEquiv.trans (Equiv.prodCongr eA eB))
  have hcard := Fintype.card_congr equiv
  norm_num [Fintype.card_prod] at hcard
