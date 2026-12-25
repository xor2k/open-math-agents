import OMAStatements.S_mo_477053

/-!
# Size issues for pointwise right Kan extensions: proofs

Source: https://mathoverflow.net/questions/477053
-/

open OMA.S_mo_477053 CategoryTheory Limits

/-- The indicator of an ordinal, as a Bool-valued function. -/
private noncomputable def ind (o : LargeDiscrete) : LargeDiscrete → Bool :=
  fun a => @decide (a = o) (Classical.propDecidable _)

private lemma ind_self (o : LargeDiscrete) : ind o o = true := by
  unfold ind
  exact @decide_eq_true _ (Classical.propDecidable _) rfl

private lemma ind_eq_of_ne {o a : LargeDiscrete} (h : a ≠ o) : ind o a = false := by
  unfold ind
  exact @decide_eq_false _ (Classical.propDecidable _) h

/-- Any family indexed by LargeDiscrete whose indicators are separated is impossible
in Type 0. -/
private lemma no_separation {X : Type} (Φ : LargeDiscrete → X) (v : LargeDiscrete → X → Bool)
    (hv : ∀ o a, v a (Φ o) = ind o a) : False := by
  apply not_injective_of_ordinal (fun o : Ordinal.{0} => Φ ⟨o⟩)
  intro o₁ o₂ h
  have h' : Φ ⟨o₁⟩ = Φ ⟨o₂⟩ := h
  by_contra hne
  have hne' : (⟨o₁⟩ : LargeDiscrete) ≠ ⟨o₂⟩ := fun e => hne (congrArg LargeDiscrete.ord e)
  have h3 : v ⟨o₁⟩ (Φ ⟨o₁⟩) = v ⟨o₁⟩ (Φ ⟨o₂⟩) := congrArg (v ⟨o₁⟩) h'
  rw [hv ⟨o₁⟩ ⟨o₁⟩, hv ⟨o₂⟩ ⟨o₁⟩, ind_self, ind_eq_of_ne hne'] at h3
  exact Bool.noConfusion h3

private lemma no_ran : ¬ toPoint.HasRightKanExtension constBool := by
  intro hR
  let G : Discrete PUnit.{1} ⥤ Type := (Functor.const _).obj PUnit.{1}
  let β : LargeDiscrete → (toPoint ⋙ G ⟶ constBool) := fun o =>
    { app := fun a => TypeCat.ofHom (fun _ => ind o a)
      naturality := by
        intro a b f
        have h : a = b := PLift.down f
        subst h
        rfl }
  let σ : LargeDiscrete → (G ⟶ toPoint.rightKanExtension constBool) := fun o =>
    Functor.liftOfIsRightKanExtension (F' := toPoint.rightKanExtension constBool)
      (α := toPoint.rightKanExtensionCounit constBool) (G := G) (β := β o)
  apply no_separation (fun o => (σ o).app ⟨PUnit.unit⟩ PUnit.unit)
    (fun a (x : (toPoint.rightKanExtension constBool).obj ⟨PUnit.unit⟩) =>
      ((toPoint.rightKanExtensionCounit constBool).app a x : Bool))
  intro o a
  have hfac := Functor.liftOfIsRightKanExtension_fac
    (F' := toPoint.rightKanExtension constBool)
    (α := toPoint.rightKanExtensionCounit constBool) (G := G) (β := β o)
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hfac a) PUnit.unit
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_477053.main := by
  refine ⟨?_, ?_⟩
  · intro A _ B _ C _ _ K F h
    have hp : K.HasPointwiseRightKanExtension F := fun b => by
      obtain ⟨J, _, L, hL⟩ := h b
      have : HasLimit (StructuredArrow.proj b K ⋙ F) :=
        Functor.Initial.hasLimit_of_comp L
      exact this
    exact ⟨hp, inferInstance⟩
  · refine ⟨inferInstance, no_ran, ?_⟩
    intro hp
    exact no_ran inferInstance
