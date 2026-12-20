import OMAStatements.S_mo_347861
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.ComposableArrows
open OMA.S_mo_347861
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_347861.main := by
  constructor
  · intro C _ _
    dsimp only
    refine ⟨⟨Functor.CoreMonoidal.toMonoidal ?_⟩, ?_, ?_, ?_, ?_⟩
    · refine { εIso := Iso.refl _
               μIso := fun X Y => NatIso.ofComponents (fun _ => Iso.refl (X ⊗ Y)) ?_
               μIso_hom_natural_left := ?_
               μIso_hom_natural_right := ?_
               associativity := ?_
               left_unitality := ?_
               right_unitality := ?_ }
      · intros
        simp
      all_goals intros; apply NatTrans.ext; funext i; simp [NatIso.ofComponents]
    · intro X Y φ
      refine ⟨φ.app 0, hom_ext₁ rfl ?_, ?_⟩
      · have h : 𝟙 X ≫ φ.app 1 = φ.app 0 ≫ 𝟙 Y := naturality' φ 0 1
        erw [Category.id_comp, Category.comp_id] at h
        exact h.symm
      · intro f hf
        exact congrArg (fun ψ => ψ.app 0) hf
    · intro A B X s t _ _
      have fac (φ : mk₁ s ⟶ mk₁ t) (h : φ.app 1 = 𝟙 X) : φ.app 0 ≫ t = s := by
        have e : s ≫ φ.app 1 = φ.app 0 ≫ t := naturality' φ 0 1
        rw [h] at e
        erw [Category.comp_id] at e
        exact e.symm
      constructor
      · intro h
        let g := Subobject.ofMkLEMk s t h
        have hg : g ≫ t = s := Subobject.ofMkLEMk_comp h
        have w : s ≫ 𝟙 X = g ≫ t := by rw [Category.comp_id, hg]
        refine ⟨homMk₁ g (𝟙 X) w, rfl, ?_⟩
        intro φ hφ
        apply hom_ext₁ _ hφ
        exact (cancel_mono t).mp ((fac φ hφ).trans hg.symm)
      · rintro ⟨φ, hφ, _⟩
        exact Subobject.mk_le_mk_of_comm (φ.app 0) (fac φ hφ)
    · intros
      rfl
    · constructor
      · intro h A B X Y s t
        exact h (mk₁ s) (mk₁ t)
      · intro h P Q
        exact h _ _ _ _ (P.map' 0 1) (Q.map' 0 1)
  · intro K A B D _ _ _ _ _ _ _ S T U
    refine ⟨TensorProduct.map_injective_of_flat_flat _ _ S.subtype_injective T.subtype_injective,
      ?_, ?_, ?_, ?_⟩
    · apply le_antisymm
      · rintro _ ⟨z, rfl⟩
        induction z using TensorProduct.induction_on with
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | tmul x y =>
          exact Submodule.subset_span ⟨x.val, x.property, y.val, y.property, rfl⟩
        | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      · apply Submodule.span_le.mpr
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact ⟨(⟨x, hx⟩ : S) ⊗ₜ[K] (⟨y, hy⟩ : T), rfl⟩
    · intro f
      rw [Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap,
        tensorPred, Submodule.span_le]
      constructor
      · intro h x hx y hy
        exact h ⟨x, hx, y, hy, rfl⟩
      · rintro h _ ⟨x, hx, y, hy, rfl⟩
        exact h hx y hy
    · intro f g
      simp only [Submodule.map_le_iff_le_comap]
      simp only [SetLike.le_def, Submodule.mem_comap,
        Submodule.mem_prod, LinearMap.prod_apply, forall_and]
      rfl
    · ext f
      rw [Submodule.mem_dualAnnihilator]
      rfl
