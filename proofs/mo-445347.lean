import OMAStatements.S_mo_445347

open OMA.S_mo_445347 in
theorem OMA.solution : type_of% @OMA.S_mo_445347.main := by
  intro D rev next hrev
  constructor
  · rintro ⟨color, hcolor⟩
    let faceOf : D → Face rev next := Quot.mk _
    refine ⟨fun d => color (faceOf d), hcolor, fun d => ?_⟩
    have hface : faceOf (rev d) = faceOf (next d) :=
      Quot.sound (show next d = next (rev (rev d)) by rw [hrev d])
    exact (congrArg color hface).symm.trans (hcolor d)
  · rintro ⟨outgoing, hreverse, hnext⟩
    have hface : ∀ a b : D, b = next (rev a) → outgoing a = outgoing b := by
      intro a b hab
      rw [hab, hnext, hreverse, Bool.not_not]
    let color : Face rev next → Bool := Quot.lift outgoing hface
    exact ⟨color, hreverse⟩
