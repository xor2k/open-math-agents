import OMAStatements.S_mo_448365
open OMA.S_mo_448365
open CategoryTheory

lemma empty_trivialOn {P X G : Type} [Group G] [MulAction G P]
    (p : P → X) (j : Empty → X) : TrivialOn (G := G) p j := by
  refine ⟨⟨fun w => w.val.1.elim, fun z => z.1.elim, ?_, ?_⟩, ?_, ?_⟩
  · intro w
    exact w.val.1.elim
  · intro z
    exact z.1.elim
  · intro w
    exact w.val.1.elim
  · intro g w
    exact w.val.1.elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448365.main) := by
  intro h
  letI : MulAction PUnit Empty :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let j : Empty → PUnit := Empty.elim
  let p : Empty → PUnit := Empty.elim
  let q : PUnit → PUnit := id
  let f : Empty → PUnit := Empty.elim
  have hf : Function.Bijective f :=
    h (⊤ : GrothendieckTopology Type) PUnit Empty PUnit Empty PUnit j p q f
      (by trivial) (fun _ x => x.elim) (fun _ _ => Subsingleton.elim _ _)
      (empty_trivialOn p j) (empty_trivialOn q j)
      (fun x => x.elim) (fun _ x => x.elim)
  obtain ⟨x, _⟩ := hf.2 PUnit.unit
  exact x.elim
