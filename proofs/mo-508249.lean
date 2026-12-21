import OMAStatements.S_mo_508249

open CategoryTheory MonoidalCategory DerivedCategory OMA.S_mo_508249

namespace OMA_Helpers

theorem pairing {A B E : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    (f : A → B → E)
    (h₁ : ∀ a b c, f (a + b) c = f a c + f b c)
    (h₂ : ∀ a b c, f a (b + c) = f a b + f a c) :
    ∃! g : TensorProduct ℤ A B →ₗ[ℤ] E,
      ∀ a b, g (TensorProduct.tmul ℤ a b) = f a b := by
  let l (a : A) : B →ₗ[ℤ] E := (AddMonoidHom.mk' (f a) (h₂ a)).toIntLinearMap
  have hl : ∀ a b, l (a + b) = l a + l b := by
    intro a b
    ext c
    exact h₁ a b c
  let L := (AddMonoidHom.mk' l hl).toIntLinearMap
  refine ⟨TensorProduct.lift L, fun a b => rfl, ?_⟩
  intro g hg
  apply TensorProduct.ext
  ext a b
  exact hg a b

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_508249.main := by
  intro C _ J _ _ _ _ _ _ ι shiftTensor F G H φ p q
  refine OMA_Helpers.pairing (fun α β =>
    ι.hom ≫ (λ_ (𝟙_ (D J))).inv ≫ (ι.inv ⊗ₘ ι.inv) ≫ (α ⊗ₘ β) ≫
      (shiftTensor (Q.obj F) (Q.obj G) p q).hom ≫
        (shiftFunctor (D J) (p + q)).map
          (Functor.LaxMonoidal.μ Q F G ≫ Q.map φ)) ?_ ?_
  · intros
    simp only [MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]
  · intros
    simp only [MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add]
