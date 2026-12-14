import OMAStatements.S_mo_155179

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  classical
  intro A _ _ e
  constructor
  · rintro ⟨m, hassoc, haddL, haddR, hleft, hright⟩
    let L (a : A) : A →+ A :=
      { toFun := m a
        map_zero' := by
          have h : m a 0 = m a 0 + m a 0 := by
            simpa only [zero_add] using haddR a 0 0
          exact add_left_cancel (h.symm.trans (add_zero (m a 0)).symm)
        map_add' := haddR a }
    let R (b : A) : A →+ A :=
      { toFun := fun a => m a b
        map_zero' := by
          have h : m 0 b = m 0 b + m 0 b := by
            simpa only [zero_add] using haddL 0 0 b
          exact add_left_cancel (h.symm.trans (add_zero (m 0 b)).symm)
        map_add' := fun a c => haddL a c b }
    refine ⟨Set.range L, ?_, ?_⟩
    · intro a
      exact ⟨L a, ⟨a, rfl⟩, hright a⟩
    · intro b
      refine ⟨R b, hleft b, ?_⟩
      intro f hf
      rcases hf with ⟨a, rfl⟩
      intro x
      exact (hassoc a x b).symm
  · rintro ⟨S, hS, hG⟩
    choose f hf hfe using hS
    choose g hge hcomm using hG
    have hfg (a b : A) : f a b = g b a := by
      simpa only [hfe, hge] using (hcomm b (f a) (hf a) e)
    refine ⟨fun a b => f a b, ?_, ?_, ?_, ?_, hfe⟩
    · intro a b c
      calc
        f (f a b) c = g c (f a b) := hfg (f a b) c
        _ = f a (g c b) := (hcomm c (f a) (hf a) b).symm
        _ = f a (f b c) := congrArg (fun x : A => f a x) (hfg b c).symm
    · intro a b c
      calc
        f (a + b) c = g c (a + b) := hfg (a + b) c
        _ = g c a + g c b := (g c).map_add a b
        _ = f a c + f b c := by rw [hfg a c, hfg b c]
    · intro a b c
      exact (f a).map_add b c
    · intro a
      exact (hfg e a).trans (hge a)
