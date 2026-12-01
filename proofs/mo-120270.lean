import OMAStatements.S_mo_120270

theorem OMA.solution : type_of% @OMA.S_mo_120270.main := by
  intro Z W A B p q f hp hq
  constructor
  · rintro ⟨g, hg⟩ z z'
    rw [← hg z, ← hg z']
    exact ⟨congrArg g, fun h => g.injective h⟩
  · intro hf
    let g : A → B := fun a => q (f (Function.surjInv hp a))
    have hg (z : Z) : g (p z) = q (f z) :=
      (hf (Function.surjInv hp (p z)) z).mp (Function.surjInv_eq hp (p z))
    have hg_inj : Function.Injective g := by
      intro a a' h
      obtain ⟨z, rfl⟩ := hp a
      obtain ⟨z', rfl⟩ := hp a'
      exact (hf z z').mpr ((hg z).symm.trans (h.trans (hg z')))
    have hg_surj : Function.Surjective g := by
      intro b
      obtain ⟨w, hw⟩ := hq b
      obtain ⟨z, rfl⟩ := f.surjective w
      exact ⟨p z, (hg z).trans hw⟩
    exact ⟨Equiv.ofBijective g ⟨hg_inj, hg_surj⟩, hg⟩
