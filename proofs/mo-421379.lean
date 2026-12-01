import OMAStatements.S_mo_421379

theorem OMA.solution : type_of% @OMA.S_mo_421379.main := by
  intro X d mul _ refl tri tensor _ _
  constructor
  · rintro ⟨R, nonexpansive, adjUnit, adjCounit⟩ a y
    refine ⟨R a y, fun x => le_antisymm ?_ ?_⟩
    · calc
        d (mul a x) y ≤ d (mul a x) (mul a (R a y)) := by
          simpa only [adjCounit a y, add_zero] using tri (mul a x) (mul a (R a y)) y
        _ ≤ d x (R a y) := by
          simpa only [refl a, zero_add] using tensor a a x (R a y)
    · calc
        d x (R a y) ≤ d (R a (mul a x)) (R a y) := by
          simpa only [adjUnit a x, zero_add] using tri x (R a (mul a x)) (R a y)
        _ ≤ d (mul a x) y := nonexpansive a (mul a x) y
  · intro represented
    choose R profile using represented
    have adjCounit (a y : X) : d (mul a (R a y)) y = 0 :=
      (profile a y (R a y)).trans (refl (R a y))
    refine ⟨R, ?_, ?_, adjCounit⟩
    · intro a y z
      rw [← profile a z (R a y)]
      simpa only [adjCounit a y, zero_add] using tri (mul a (R a y)) y z
    · intro a x
      exact (profile a (mul a x) x).symm.trans (refl (mul a x))
