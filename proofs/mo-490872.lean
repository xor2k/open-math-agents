import OMAStatements.S_mo_490872

theorem OMA.solution : type_of% @OMA.S_mo_490872.main := by
  intro H _ G L
  let ι : G ⧸ L.subgroupOf G → H ⧸ L := fun q =>
    Quotient.liftOn' q (fun g : G => ((g : H) : H ⧸ L)) fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h
      apply QuotientGroup.eq.mpr
      exact h
  refine ⟨ι, ⟨fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro g q
    refine Quotient.inductionOn' q ?_
    intro a
    rfl
  · intro q r
    refine Quotient.inductionOn' q ?_
    intro a
    refine Quotient.inductionOn' r ?_
    intro b h
    change ((a : H) : H ⧸ L) = ((b : H) : H ⧸ L) at h
    rw [QuotientGroup.eq] at h
    apply QuotientGroup.eq.mpr
    exact h
  · intro f hf
    funext q
    exact Quotient.inductionOn' q fun a => hf.1 a
