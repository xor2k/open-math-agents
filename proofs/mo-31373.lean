import OMAStatements.S_mo_31373

open Set

theorem OMA.solution : type_of% @OMA.S_mo_31373.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ f
    constructor
    · rintro ⟨hcont, hsurj, hirr⟩
      refine ⟨hcont, hsurj, fun s hs => ?_⟩
      change Dense (range s)
      apply dense_iff_closure_eq.mpr
      apply hirr _ isClosed_closure
      exact eq_univ_of_forall fun y => ⟨s y, subset_closure (mem_range_self y), hs y⟩
    · rintro ⟨hcont, hsurj, hdense⟩
      refine ⟨hcont, hsurj, fun C hC himage => ?_⟩
      have hfiber (y : Y) : ∃ x ∈ C, f x = y := by
        have hy : y ∈ f '' C := by rw [himage]; exact mem_univ y
        exact hy
      choose s hsC hs using hfiber
      have hrange : range s ⊆ C := range_subset_iff.mpr hsC
      exact hC.closure_eq.symm.trans ((hdense s hs).mono hrange).closure_eq
  · intro X Y _ _ _ f s hf hs hright
    let C : Set X := {x | s (f x) = x}
    have hC : IsClosed C := isClosed_eq (hs.comp hf.1) continuous_id
    have himage : f '' C = univ := eq_univ_of_forall fun y =>
      ⟨s y, show s (f (s y)) = s y from congrArg s (hright y), hright y⟩
    have hfull := hf.2.2 C hC himage
    intro x
    have hx : x ∈ C := hfull.symm ▸ mem_univ x
    exact hx
  · refine ⟨Bool, Bool, ⊥, ⊤, id, ⟨continuous_bot, fun y => ⟨y, rfl⟩, ?_⟩, ?_⟩
    · intro C _ himage
      exact (image_id C).symm.trans himage
    · intro hclosed
      have h := hclosed {true} (@isClosed_discrete Bool ⊥ (discreteTopology_bot Bool) _)
      rw [image_id] at h
      have htop : @IndiscreteTopology Bool ⊤ := @IndiscreteTopology.mk Bool ⊤ rfl
      rcases (@IndiscreteTopology.isClosed_iff Bool ⊤ htop _).mp h with h | h
      · have ht : true ∈ ({true} : Set Bool) := mem_singleton true
        rw [h] at ht
        exact ht
      · have hf : false ∈ ({true} : Set Bool) := h.symm ▸ mem_univ false
        simp at hf
