import OMAStatements.S_mo_282173
import Mathlib

open CategoryTheory CategoryTheory.Limits FormalCoproduct

namespace OMA_Helpers

variable (C : Type) [Groupoid.{0} C]

def topology : GrothendieckTopology (FormalCoproduct.{0} C) where
  sieves X := { S | ∀ (c : C) (f : (incl C).obj c ⟶ X), S f }
  top_mem' _ _ _ := trivial
  pullback_stable' _ _ _ f h c g := h c (g ≫ f)
  transitive' _ _ h R k c f := by
    have e : R (𝟙 _ ≫ f) := k (h c f) c (𝟙 _)
    simpa using e

lemma cover (X : FormalCoproduct.{0} C) (S : Sieve X) :
    S ∈ topology C X ↔
      ∀ i : X.I, ∃ (Y : FormalCoproduct.{0} C) (f : Y ⟶ X) (j : Y.I), S f ∧ f.f j = i := by
  constructor
  · intro h i
    exact ⟨_, Hom.fromIncl i (𝟙 (X.obj i)), PUnit.unit, h _ _, rfl⟩
  · intro h c g
    rw [← Hom.fromIncl_asSigma g]
    generalize Hom.asSigma g = p
    obtain ⟨i, a⟩ := p
    obtain ⟨Y, f, j, hf, rfl⟩ := h i
    let l : (incl C).obj c ⟶ Y := Hom.fromIncl j (a ≫ inv (f.φ j))
    have e : l ≫ f = Hom.fromIncl (f.f j) a := by
      refine hom_ext ?_ ?_
      · rfl
      intro u
      change ((a ≫ inv (f.φ j)) ≫ f.φ j) ≫ eqToHom (rfl : X.obj (f.f j) = _) = a
      simp
    rw [← e]
    exact S.downward_closed hf l

lemma dense : (incl.{0} C).IsDenseSubsite ⊥ (topology C) where
  isCoverDense' := ⟨fun _ _ f => Presieve.in_coverByImage _ f⟩
  functorPushforward_mem_iff := by
    intro X S
    change _ ↔ S = ⊤
    constructor
    · intro h
      obtain ⟨Y, a, b, ha, _⟩ := h X (𝟙 _)
      apply top_unique
      intro Z f _
      simpa using S.downward_closed ha (f ≫ inv a)
    · rintro rfl c f
      exact ⟨X, 𝟙 _, f, trivial, by simp⟩

lemma comparison (A : Type 1) [Category.{0} A] [HasLimits A] :
    Nonempty ((Cᵒᵖ ⥤ A) ≌ Sheaf (topology C) A) := by
  let := dense C
  exact ⟨(sheafBotEquivalence A).symm.trans
    ((incl C).sheafPushforwardContinuous A ⊥ (topology C)).asEquivalence.symm⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_282173.main := by
  intro G _ B b h
  let : (inducedFunctor b).EssSurj := by
    constructor
    intro x
    obtain ⟨y, ⟨f⟩⟩ := h x
    exact ⟨y, ⟨asIso f⟩⟩
  let : (inducedFunctor b).IsEquivalence := {}
  refine ⟨topology (InducedCategory G b), cover _, ?_⟩
  intro A _ _
  obtain ⟨e⟩ := comparison (InducedCategory G b) A
  let E := (inducedFunctor b).asEquivalence.symm.trans
    (Groupoid.invEquivalence (InducedCategory G b))
  exact ⟨E.congrLeft.trans e⟩
