import OMAStatements.S_mo_324179

open Set

theorem OMA.solution : type_of% @OMA.S_mo_324179.main := by
  intro X Y _ _ _ _ f hf hsection d hdim ι _ U hUopen hUcover
  obtain ⟨s, hs, hfs⟩ := hsection
  obtain ⟨k, V, hVopen, hVcover, hVrefine, hVdim⟩ :=
    hdim (fun i => f ⁻¹' U i) (fun i => (hUopen i).preimage hf)
      (fun x => hUcover (f x))
  refine ⟨k, fun j => s ⁻¹' V j, fun j => (hVopen j).preimage hs,
    fun y => hVcover (s y), ?_, fun y => hVdim (s y)⟩
  intro j
  obtain ⟨i, hi⟩ := hVrefine j
  refine ⟨i, fun y hy => ?_⟩
  simpa only [mem_preimage, hfs y] using hi hy
