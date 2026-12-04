import OMAStatements.S_mo_155179

open OMA.S_mo_155179

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  intro A _ _ e
  constructor
  · rintro ⟨m, hAssoc, hLeft, hRight, hUnitLeft, hUnitRight⟩
    let L (a : A) : A →+ A :=
      { toFun := m a
        map_zero' := by
          have h : m a 0 + m a 0 = m a 0 + 0 := by
            simpa only [add_zero] using (hRight a 0 0).symm
          exact add_left_cancel h
        map_add' := hRight a }
    let R (b : A) : A →+ A :=
      { toFun := fun a => m a b
        map_zero' := by
          have h : m 0 b + m 0 b = m 0 b + 0 := by
            simpa only [add_zero] using (hLeft 0 0 b).symm
          exact add_left_cancel h
        map_add' := fun a c => hLeft a c b }
    refine ⟨Set.range L, ?_, ?_⟩
    · intro a
      exact ⟨L a, ⟨a, rfl⟩, hUnitRight a⟩
    · intro b
      refine ⟨R b, hUnitLeft b, ?_⟩
      rintro f ⟨a, rfl⟩ x
      exact (hAssoc a x b).symm
  · rintro ⟨S, hS, hT⟩
    classical
    choose f hfS hfe using hS
    choose g hge hg using hT
    have hc (a b x : A) : f a (g b x) = g b (f a x) :=
      hg b (f a) (hfS a) x
    have hm (a b : A) : f a b = g b a := by
      simpa only [hge, hfe] using hc a b e
    refine ⟨fun a b => f a b, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      change f (f a b) c = f a (f b c)
      rw [hm (f a b) c, hm b c]
      exact (hc a c b).symm
    · intro a b c
      change f (a + b) c = f a c + f b c
      rw [hm (a + b) c, hm a c, hm b c, map_add]
    · intro a b c
      exact map_add (f a) b c
    · intro a
      exact (hm e a).trans (hge a)
    · exact hfe
