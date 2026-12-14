import OMAStatements.S_mo_385059

open CategoryTheory OMA.S_mo_385059

theorem OMA.solution : type_of% @OMA.S_mo_385059.main := by
  have split_inj : ∀ (k G : Type) [CommRing k] [Group G] (A B : Rep k G)
      (i : A ⟶ B) (r : B ⟶ A), i ≫ r = 𝟙 A →
      ∀ n : ℕ, Function.Injective ((groupCohomology.functor k G n).map i).hom := by
    intro k G _ _ A B i r h n
    let F := groupCohomology.functor k G n
    suffices Function.LeftInverse (F.map r).hom (F.map i).hom from this.injective
    intro x
    change (F.map i ≫ F.map r).hom x = x
    rw [← F.map_comp, h, F.map_id]
    rfl
  refine ⟨split_inj, ?_⟩
  · intro k G C _ _ _ A x₀ hx n
    let r : funRep (C := C) A ⟶ A := Rep.ofHom
      ({ toFun := fun (f : C → A.V) => f x₀
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl
         isIntertwining' := fun g => by
           ext f
           change A.ρ g (f (g⁻¹ • x₀)) = A.ρ g (f x₀)
           rw [hx] } : Representation.IntertwiningMap (funRep (C := C) A).ρ A.ρ)
    exact split_inj k G A _ (constHom (C := C) A) r (by ext; rfl) n
