import OMAStatements.S_mo_309672

open OMA.S_mo_309672

theorem OMA.solution : type_of% @OMA.S_mo_309672.main := by
  intro a b f hab hmaps hinvol hmid
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hfa := hmaps a ha
  have hlower : a ≤ f a := hfa.1
  have hupper : f a ≤ b := hfa.2
  refine ⟨(a + f a) / 2, ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · calc
      f ((a + f a) / 2) = (f a + f (f a)) / 2 := hmid a ha (f a) hfa
      _ = (a + f a) / 2 := by rw [hinvol a ha, add_comm (f a) a]
