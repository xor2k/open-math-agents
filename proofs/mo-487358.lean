import OMAStatements.S_mo_487358

open OMA.S_mo_487358

theorem OMA.solution : type_of% @OMA.S_mo_487358.main := by
  refine ⟨⟨Sum.inl ()⟩, ⟨fun x => Eq.refl (l (t x)), rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  cases s with
  | inl u => exact Bool.false_ne_true hs
  | inr x => exact x.elim
