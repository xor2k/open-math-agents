import OMAStatements.S_mo_69672

/-!
Source: https://mathoverflow.net/questions/69672
Credit: @Kay0k1

Posetal strict case of internal hom: for nerves of preorders the pointwise ordered monotone maps have the cartesian exponential universal property. Proved on order data, not general weak complicial sets.
-/

theorem OMA.solution : type_of% @OMA.S_mo_69672.main := by
  intro A B C ia ib ic
  refine ⟨⟨fun f => ⟨fun a => ⟨fun b => f (a,b), ?_⟩, ?_⟩,
    fun g => ⟨fun x => g x.1 x.2, ?_⟩, ?_, ?_⟩⟩
  · intro x y h
    exact f.monotone (Prod.mk_le_mk.mpr ⟨le_rfl,h⟩)
  · intro x y h b
    exact f.monotone (Prod.mk_le_mk.mpr ⟨h,le_rfl⟩)
  · intro x y h
    exact le_trans (g.monotone h.1 x.2) ((g y.1).monotone h.2)
  · intro f; rfl
  · intro g; rfl
