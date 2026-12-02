import OMAStatements.S_mo_340111

open CategoryTheory

/--
Use the topology in which every sieve covers, as in user139854's comment on
MathOverflow 340111. On the chain `false ≤ true`, the empty cover of `true`
has a matching family and descent data for the representable associated to
`false`. Either gluing condition would give a morphism `true ⟶ false`.
-/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340111.main) := by
  let R : Sieve true := ⊥
  have hR : R ∈ (⊤ : GrothendieckTopology Bool) true :=
    GrothendieckTopology.top_covering
  have noHom (f : true ⟶ false) : False :=
    (by decide : ¬ (true ≤ false)) (leOfHom f)
  intro h
  rcases h with hSheaf | hStack
  · have sheaf := hSheaf Bool ⊤ false
    let x : Presieve.FamilyOfElements (yoneda.obj false) R.arrows :=
      fun _ _ hf => False.elim hf
    have hx : x.Compatible := by
      intro _ _ _ _ _ _ _ hf
      exact hf.elim
    obtain ⟨f, _⟩ := sheaf R hR x hx
    exact noHom f
  · let F := S_mo_340111.fibresOfOver false
    let : F.IsStack (⊤ : GrothendieckTopology Bool) := hStack Bool ⊤ false
    have noIndex (i : R.arrows.category) : False := i.property
    let D : F.DescentData (fun (i : R.arrows.category) => i.obj.hom) :=
      { obj := fun i => (noIndex i).elim
        hom := by
          intro _ _ i
          exact (noIndex i).elim
        pullHom_hom := by
          intro _ _ _ _ _ _ i
          exact (noIndex i).elim
        hom_self := by
          intro _ _ i
          exact (noIndex i).elim
        hom_comp := by
          intro _ _ i
          exact (noIndex i).elim }
    obtain ⟨M, _⟩ := (Pseudofunctor.IsStack.essSurj_of_sieve F R hR).mem_essImage D
    change Discrete (true ⟶ false) at M
    exact noHom M.as
