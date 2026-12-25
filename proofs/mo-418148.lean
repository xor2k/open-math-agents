import OMAStatements.S_mo_418148
import Mathlib

namespace OMA_Helpers

open CategoryTheory

universe w

lemma part1 (A B : Type 1) [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B]
    (F : A ⥤ B) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F]
    (hF : ∀ X : A, Limits.IsZero (F.obj X) → Limits.IsZero X) : F.Faithful := by
  have key : ∀ {X Y : A} (h : X ⟶ Y), F.map h = 0 → h = 0 := by
    intro X Y h hh
    have e : F.map (Limits.factorThruImage h) ≫ F.map (Limits.image.ι h) = 0 := by
      rw [← F.map_comp, Limits.image.fac, hh]
    have e2 : F.map (Limits.image.ι h) = 0 := by
      rw [← cancel_epi (F.map (Limits.factorThruImage h)), e, Limits.comp_zero]
    have hz : Limits.IsZero (F.obj (Limits.image h)) := by
      rw [Limits.IsZero.iff_id_eq_zero, ← cancel_mono (F.map (Limits.image.ι h)), e2,
        Limits.comp_zero, Limits.comp_zero]
    rw [← Limits.image.fac h, (hF _ hz).eq_of_src (Limits.image.ι h) 0, Limits.comp_zero]
  refine ⟨fun {X Y f g} h => ?_⟩
  rw [← sub_eq_zero]
  exact key _ (by rw [F.map_sub, h, sub_self])

open Polynomial

noncomputable abbrev mulX : ModuleCat.of ℚ[X] ℚ[X] ⟶ ModuleCat.of ℚ[X] ℚ[X] :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ[X] ℚ[X] X)

lemma mulX_apply (p : ℚ[X]) : mulX.hom p = p * X := by
  simp [mulX, LinearMap.toSpanSingleton_apply]

instance : Mono mulX := by
  rw [ModuleCat.mono_iff_injective]
  intro p q h
  have h' : p * X = q * X := by
    rw [← mulX_apply, ← mulX_apply]; exact h
  exact mul_right_cancel₀ X_ne_zero h'

noncomputable abbrev S : ShortComplex (ModuleCat.{0} ℚ[X]) :=
  ShortComplex.mk mulX (Limits.cokernel.π mulX) (Limits.cokernel.condition _)

lemma hS : S.ShortExact where
  exact := ShortComplex.exact_cokernel mulX
  mono_f := by dsimp [S]; infer_instance
  epi_g := by dsimp [S]; infer_instance

lemma no_section (s : Limits.cokernel mulX ⟶ ModuleCat.of ℚ[X] ℚ[X])
    (hs : s ≫ Limits.cokernel.π mulX = 𝟙 _) : False := by
  have h0 : mulX ≫ (Limits.cokernel.π mulX ≫ s) = 0 := by
    rw [← Category.assoc, Limits.cokernel.condition, Limits.zero_comp]
  have h1 : Limits.cokernel.π mulX ≫ s = 0 := by
    generalize Limits.cokernel.π mulX ≫ s = t at h0
    have h2 : t.hom (mulX.hom (1 : ℚ[X])) = 0 := by
      have := congrArg (fun g => g.hom (1 : ℚ[X])) h0
      simpa using this
    rw [mulX_apply, one_mul] at h2
    have h3 : (X : ℚ[X]) * t.hom (1 : ℚ[X]) = 0 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]; exact h2
    have h4 : t.hom (1 : ℚ[X]) = (0 : ℚ[X]) := (mul_eq_zero.mp h3).resolve_left X_ne_zero
    exact ModuleCat.hom_ext (LinearMap.ext_ring h4)
  have h5 : s = 0 := by
    rw [← cancel_epi (Limits.cokernel.π mulX), h1, Limits.comp_zero]
  have h6 : Limits.cokernel.π mulX = 0 := by
    rw [← Category.comp_id (Limits.cokernel.π mulX), ← hs, h5, Limits.zero_comp,
      Limits.comp_zero]
  have h7 : Epi mulX := Preadditive.epi_of_cokernel_zero h6
  rw [ModuleCat.epi_iff_surjective] at h7
  obtain ⟨p, hp⟩ := h7 (1 : ℚ[X])
  have h8 : p * X = 1 := by rw [← mulX_apply]; exact hp
  simpa using congrArg (eval 0) h8

lemma part2 [HasDerivedCategory.{w} (ModuleCat.{0} ℚ[X])] :
    hS.singleδ ≠ 0 ∧ ∀ n : ℤ,
      (DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ[X]) n).map hS.singleδ = 0 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₃ _
      hS.singleTriangle_distinguished (𝟙 _) (by
        rw [Category.id_comp]; exact h)
    obtain ⟨s, rfl⟩ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ[X]) 0).map_surjective g
    refine no_section s ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ[X]) 0).map_injective ?_)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact hg.symm
  · intro n
    rcases lt_or_ge n 0 with hn | hn
    · exact (DerivedCategory.isZero_of_isGE _ 0 n hn).eq_of_src _ _
    · have : (((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ[X]) 0).obj S.X₁)⟦(1 : ℤ)⟧).IsLE
          (-1) := DerivedCategory.TStructure.t.isLE_shift _ 0 1 (-1) (by norm_num)
      exact (DerivedCategory.isZero_of_isLE _ (-1) n (by omega)).eq_of_tgt _ _

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_418148.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ _ _ F _ _ _ hF
    exact OMA_Helpers.part1 A B F hF
  · letI := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
    exact ⟨_, _, OMA_Helpers.hS.singleδ, OMA_Helpers.part2⟩
