import OMAStatements.S_mo_241921

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_241921

universe v u w z

private theorem mono_iff_coyoneda {C : Type z} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    Mono f ↔ ∀ X : Cᵒᵖ, Mono ((coyoneda.obj X).map f) := by
  constructor
  · intro hf X
    exact (mono_iff_injective _).2 fun g h e => (cancel_mono f).1 e
  · intro hf
    exact ⟨fun {X} g h e => (mono_iff_injective _).1 (hf (op X)) e⟩

private theorem holds_iff_coyoneda {D : Type u} [Category.{v} D] {C : Type z}
    [Category.{v} C] (F : D ⥤ C) (a : Atom.{v,u,w} D) :
    a.Holds F ↔ ∀ X : Cᵒᵖ, a.Holds (F ⋙ coyoneda.obj X) := by
  cases a with
  | @equation A B f g =>
    constructor
    · intro h X
      exact congrArg (coyoneda.obj X).map h
    · intro h
      simpa [Atom.Holds] using types_congr_hom (h (op (F.obj A))) (𝟙 (F.obj A))
  | mono f => exact mono_iff_coyoneda (F.map f)
  | @iso A B f =>
    constructor
    · intro h X
      have : IsIso (F.map f) := h
      exact (coyoneda.obj X).map_isIso (F.map f)
    · intro h
      have : Mono (F.map f) := (mono_iff_coyoneda _).2 fun X => by
        have : IsIso ((coyoneda.obj X).map (F.map f)) := h X
        infer_instance
      obtain ⟨g, hg⟩ := (isIso_iff_bijective _).1 (h (op (F.obj B))) |>.2 (𝟙 (F.obj B))
      change g ≫ F.map f = 𝟙 (F.obj B) at hg
      refine ⟨⟨g, ?_, hg⟩⟩
      apply (cancel_mono (F.map f)).1
      simp [Category.assoc, hg]
  | limit K c =>
    constructor
    · rintro ⟨h⟩ X
      exact ⟨(isLimitOfPreserves (coyoneda.obj X) h).ofIsoLimit (Functor.mapConeMapCone c)⟩
    · intro h
      exact ⟨coyonedaJointlyReflectsLimits _ _ fun X =>
        (h X).some.ofIsoLimit (Functor.mapConeMapCone c).symm⟩
  | @factor A S B f s =>
    constructor
    · rintro ⟨hs, t, ht⟩ X
      refine ⟨(mono_iff_coyoneda _).1 hs X, (coyoneda.obj X).map t, ?_⟩
      exact ((coyoneda.obj X).map_comp t (F.map s)).symm.trans
        (congrArg (coyoneda.obj X).map ht)
    · intro h
      refine ⟨(mono_iff_coyoneda _).2 (fun X => (h X).1), ?_⟩
      obtain ⟨t, ht⟩ := (h (op (F.obj A))).2
      exact ⟨t (𝟙 (F.obj A)), by simpa using types_congr_hom ht (𝟙 (F.obj A))⟩

theorem OMA.solution : type_of% @OMA.S_mo_241921.main := by
  intro D _ premises conclusions valid C _ F hPremises a ha
  apply (holds_iff_coyoneda F a).2
  intro X
  exact valid (F ⋙ coyoneda.obj X) (fun b hb => (holds_iff_coyoneda F b).1 (hPremises b hb) X) a ha
