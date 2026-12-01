import OMAStatements.S_mo_173222

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_173222.main := by
  intro C _ _ S L F _ _ _ adj
  have precomp_iff {A B : C} (s : A ⟶ B) (X : C) :
      Function.Bijective (fun g : F.obj B ⟶ X => F.map s ≫ g) ↔
        Function.Bijective (fun g : B ⟶ L.obj X => s ≫ g) := by
    calc
      _ ↔ Function.Bijective ((adj.homEquiv A X) ∘
            (fun g : F.obj B ⟶ X => F.map s ≫ g)) :=
        (Function.Bijective.of_comp_iff' (adj.homEquiv A X).bijective _).symm
      _ ↔ Function.Bijective ((fun g : B ⟶ L.obj X => s ≫ g) ∘
            (adj.homEquiv B X)) := by
        rw [show (adj.homEquiv A X) ∘ (fun g : F.obj B ⟶ X => F.map s ≫ g) =
          (fun g : B ⟶ L.obj X => s ≫ g) ∘ (adj.homEquiv B X) from
            funext (adj.homEquiv_naturality_left s)]
      _ ↔ _ := Function.Bijective.of_comp_iff _ (adj.homEquiv B X).bijective
  constructor
  · intro h A B s hs X hX
    exact (precomp_iff s X).mpr (h X hX s hs)
  · intro h X hX A B s hs
    exact (precomp_iff s X).mp (h s hs X hX)
