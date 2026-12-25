import OMAStatements.S_mo_108491
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_108491.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ _ _ _ _ X hX
    refine ⟨Triangle.mk (0 : (0 : C) ⟶ X) (𝟙 X) 0, contractibleTriangle X,
      contractible_distinguished₁ X, contractible_distinguished X, rfl, rfl,
      { hom₁ := (0 : (0 : C) ⟶ X), hom₂ := 𝟙 X, hom₃ := (0 : X ⟶ (0 : C)),
        comm₁ := ?_, comm₂ := ?_, comm₃ := ?_ },
      rfl, rfl, ?_⟩
    · exact zero_comp.trans zero_comp.symm
    · exact comp_zero.trans comp_zero.symm
    · exact zero_comp.trans zero_comp.symm
    · intro h
      exact hX ((IsZero.iff_id_eq_zero X).2 h)
  · intro C _ _ _ _ _ _ T T' hT hT' H f h1 h2
    have key : ∃ h : T.obj₃ ⟶ T'.obj₁, f = T.mor₂ ≫ h ≫ T'.mor₁ := by
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f h1
      obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ T hT (g ≫ T'.mor₂) (by
        rw [← Category.assoc, ← hg, h2])
      have hk0 : k = 0 := by
        apply (shiftFunctor C (-1 : ℤ)).map_injective
        have := H ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).inv.app T.obj₁ ≫
          (shiftFunctor C (-1 : ℤ)).map k)
        rw [Functor.map_zero]
        exact (cancel_epi ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).inv.app
          T.obj₁)).1 (this.trans comp_zero.symm)
      obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ T' hT' g (by rw [hk, hk0, comp_zero])
      exact ⟨h, by rw [hg, hh]⟩
    refine ⟨key, fun H0 => ?_⟩
    obtain ⟨h, hh⟩ := key
    rw [hh, H0 h, zero_comp, comp_zero]
  · intro C D E _ _ _ _ _ L R _ adj I hI X Y g
    have h : (adj.homEquiv _ _).symm g = 0 := (hI X).eq_of_src _ _
    rw [← (adj.homEquiv _ _).apply_symm_apply g, h, Adjunction.homEquiv_unit,
      Functor.map_zero, comp_zero]
