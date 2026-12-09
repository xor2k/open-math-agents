import OMAStatements.S_mo_285967
import Mathlib

open CategoryTheory

namespace OMA_Helpers

abbrev AA := Discrete PUnit.{1}

abbrev BB := AA ⊕ Limits.WalkingParallelPair

abbrev f0 : AA ⥤ Type := (Functor.const AA).obj PUnit.{1}

abbrev g0 : AA ⥤ BB := Sum.inl_ _ _

abbrev GG : BB ⥤ Type :=
  ((Functor.const AA).obj PUnit.{1}).sum'
    ((Functor.const Limits.WalkingParallelPair).obj PEmpty.{1})

def beta : f0 ⟶ g0 ⋙ GG where
  app := fun _ => 𝟙 _
  naturality := by intros; rfl

lemma key (L : BB ⥤ Type) (α : f0 ⟶ g0 ⋙ L) [L.IsLeftKanExtension α]
    (c : Limits.WalkingParallelPair) : IsEmpty (L.obj (Sum.inr c)) := by
  let τ := Functor.descOfIsLeftKanExtension L α GG beta
  constructor
  intro x
  have y : PEmpty.{1} := τ.app (Sum.inr c) x
  exact y.elim

instance : f0.Full :=
  ⟨fun {X Y} g => ⟨eqToHom (by apply Discrete.ext; exact Subsingleton.elim _ _),
    by ext x; rfl⟩⟩

instance : f0.Faithful := ⟨fun {_ _} a b _ => Subsingleton.elim a b⟩

instance : g0.Full := ⟨fun {_ _} h => ⟨h.down, rfl⟩⟩

instance : g0.Faithful := ⟨fun {_ _} _ _ h => congrArg ULift.down h⟩

abbrev uu : (Sum.inr Limits.WalkingParallelPair.zero : BB) ⟶ Sum.inr Limits.WalkingParallelPair.one :=
  (Sum.inr_ AA Limits.WalkingParallelPair).map Limits.WalkingParallelPairHom.left

abbrev vv : (Sum.inr Limits.WalkingParallelPair.zero : BB) ⟶ Sum.inr Limits.WalkingParallelPair.one :=
  (Sum.inr_ AA Limits.WalkingParallelPair).map Limits.WalkingParallelPairHom.right

lemma ne_uv : uu ≠ vv := by
  intro h
  have : Limits.WalkingParallelPairHom.left = Limits.WalkingParallelPairHom.right :=
    congrArg ULift.down h
  cases this

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_285967.main := by
  have ex : ∃ (L : BB ⥤ Type) (α : f0 ⟶ g0 ⋙ L), L.IsLeftKanExtension α :=
    ⟨g0.leftKanExtension f0, g0.leftKanExtensionUnit f0, inferInstance⟩
  refine ⟨⟨_, _, inferInstance, inferInstance, g0, f0, inferInstance, inferInstance,
    inferInstance, inferInstance, ex, ?_⟩,
    ⟨_, _, inferInstance, inferInstance, g0, f0, inferInstance, inferInstance,
    inferInstance, inferInstance, ex, ?_⟩⟩
  · intro L α h hf
    have := h
    apply ne_uv
    apply hf.map_injective
    ext x
    exact (key L α _).elim x
  · intro L α h hr
    have := h
    have e := key L α
    have : IsIso (L.map uu) := by
      rw [isIso_iff_bijective]
      exact ⟨fun a => (e _).elim a, fun b => (e _).elim b⟩
    have h2 := hr.reflects uu
    have w : Limits.WalkingParallelPairHom Limits.WalkingParallelPair.one
        Limits.WalkingParallelPair.zero := (inv uu).down
    exact nomatch w
