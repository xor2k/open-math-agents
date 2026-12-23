import OMAStatements.S_mo_233677

theorem OMA.solution : type_of% @OMA.S_mo_233677.main := by
  intro H F z sum sym hsum hsym hgen h0 h1
  have hz : ∀ x : H 3 3, x = z := by
    refine hgen (fun x => x = z) rfl ?_ ?_
    · intro a b c
      apply hsym
      cases h : a.val with
      | false => exact False.elim (a.property h)
      | true => rfl
    · intro x y hx hy
      rw [hx, hy, hsum]
  have step (p : Nat) (hp : p < 4)
      (hs : ∀ a b : H (2 * (p : Int) - 3) p, a = b)
      (x : Fin 3) (hx : F.mem p x) : F.mem (p + 1) x := by
    obtain ⟨a, _, ha⟩ := F.onto p hp x hx
    obtain ⟨b, _, hb⟩ := F.onto p hp 0 (F.zero p)
    apply F.kernel p x hx
    exact ha.symm.trans ((congrArg (F.code p) (hs a b)).trans hb)
  have m2 (x : Fin 3) : F.mem 2 x :=
    step 1 (by decide) h1 x (step 0 (by decide) h0 x (F.top x))
  have m3 (x : Fin 3) (hx : F.mem 3 x) : x = 0 :=
    F.bottom x (step 3 (by decide) (fun a b => (hz a).trans (hz b).symm) x hx)
  have lift (x : Fin 3) := F.onto 2 (by decide) x (m2 x)
  refine ⟨fun x => Classical.choose (lift x), ?_⟩
  intro x y h
  apply F.separated 2 x y (m2 x) (m2 y) m3
  exact (Classical.choose_spec (lift x)).2.symm.trans
    ((congrArg (F.code 2) h).trans (Classical.choose_spec (lift y)).2)
