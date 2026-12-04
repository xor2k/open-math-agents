import OMAStatements.S_mo_40866
open OMA.S_mo_40866

private def descendingWord (n : ℕ) : List (Fin 2) :=
  List.replicate n 0 ++ [1]

private lemma descendingWord_injective : Function.Injective descendingWord := by
  intro m n h
  have hlen := congrArg List.length h
  simpa [descendingWord] using hlen

private lemma descendingWord_not_lex (n : ℕ) :
    ¬ List.Lex (· < ·) (descendingWord n) (descendingWord (n + 1)) := by
  induction n with
  | zero =>
      intro h
      change List.Lex (· < ·) ([1] : List (Fin 2)) [0, 1] at h
      cases h with
      | rel h => exact (by decide : ¬ ((1 : Fin 2) < 0)) h
  | succ n ih =>
      simpa only [descendingWord, List.replicate_succ, List.cons_append, List.lex_cons_iff] using ih

theorem OMA.solution : type_of% @OMA.S_mo_40866.main := by
  classical
  let f : ℤ → List (Fin 2) := descendingWord ∘ Equiv.intEquivNat
  let e := Equiv.ofInjective f
    (descendingWord_injective.comp Equiv.intEquivNat.injective)
  let translations : Multiplicative ℤ →* Equiv.Perm ℤ :=
    { toFun := fun g => Equiv.addLeft g.toAdd
      map_one' := by
        apply Equiv.Perm.ext
        intro i
        change 0 + i = i
        exact zero_add i
      map_mul' := by
        intro g h
        apply Equiv.Perm.ext
        intro i
        change (g.toAdd + h.toAdd) + i = g.toAdd + (h.toAdd + i)
        exact add_assoc _ _ _ }
  let ρ : Multiplicative ℤ →* Equiv.Perm (List (Fin 2)) :=
    Equiv.Perm.ofSubtype.comp (e.permCongrHom.toMonoidHom.comp translations)
  have happly (g : Multiplicative ℤ) (i : ℤ) :
      ρ g (f i) = f (g.toAdd + i) := by
    change Equiv.Perm.ofSubtype (e.permCongrHom (translations g)) (f i) = _
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (show f i ∈ Set.range f from ⟨i, rfl⟩)]
    change (e (g.toAdd + e.symm (e i))).val = (e (g.toAdd + i)).val
    rw [Equiv.symm_apply_apply]
  have horbit (g : Multiplicative ℤ) : ρ g (f 0) = f g.toAdd := by
    simpa only [add_zero] using happly g 0
  refine ⟨ρ, f 0, ?_⟩
  rintro ⟨u, ⟨g, hg⟩, hmin⟩
  have hu : u = descendingWord (Equiv.intEquivNat g.toAdd) :=
    hg.symm.trans (horbit g)
  let n := Equiv.intEquivNat g.toAdd
  let j := Equiv.intEquivNat.symm (n + 1)
  have hj : ρ (Multiplicative.ofAdd j) (f 0) = descendingWord (n + 1) := by
    rw [horbit]
    change descendingWord (Equiv.intEquivNat (Equiv.intEquivNat.symm (n + 1))) = _
    rw [Equiv.apply_symm_apply]
  have hne : descendingWord (n + 1) ≠ u := by
    intro heq
    have hn : n + 1 = n := descendingWord_injective (heq.trans hu)
    omega
  have hlex := hmin (descendingWord (n + 1)) ⟨Multiplicative.ofAdd j, hj⟩ hne
  rw [hu] at hlex
  exact descendingWord_not_lex n hlex
