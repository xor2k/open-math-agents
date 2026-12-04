import OMAStatements.S_mo_420092

open OMA.S_mo_420092
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_420092.main := by
  intro C _ F
  have hYoneda (R : C) (u : F.obj (Opposite.op R)) :
      (∃ e : yoneda.obj R ≅ F, yonedaEquiv e.hom = u) ↔
        ∀ X : C, Function.Bijective (fun f : X ⟶ R => F.map f.op u) := by
    constructor
    · rintro ⟨e, he⟩ X
      have hcomp :
          (fun f : X ⟶ R => F.map f.op u) =
            (fun f : X ⟶ R => e.hom.app (Opposite.op X) f) := by
        funext f
        simpa only [he] using map_yonedaEquiv e.hom f
      rw [hcomp]
      exact (e.app (Opposite.op X)).toEquiv.bijective
    · intro h
      let τ : yoneda.obj R ⟶ F := yonedaEquiv.symm u
      haveI : IsIso τ := by
        apply (NatTrans.isIso_iff_isIso_app τ).mpr
        rintro ⟨X⟩
        apply (isIso_iff_bijective (τ.app (Opposite.op X))).mpr
        exact h X
      refine ⟨asIso τ, ?_⟩
      change yonedaEquiv τ = u
      exact (yonedaEquiv (X := R) (F := F)).apply_symm_apply u
  refine ⟨?_, hYoneda, ?_⟩
  · constructor
    · intro h
      obtain ⟨R, ⟨r⟩⟩ := h.has_representation
      let e : yoneda.obj R ≅ F := r.toIso
      refine ⟨R, yonedaEquiv e.hom, ?_⟩
      have hb := (hYoneda R (yonedaEquiv e.hom)).mp ⟨e, rfl⟩
      intro X
      exact (Function.bijective_iff_existsUnique _).mp (hb X)
    · rintro ⟨R, u, hu⟩
      have hb (X : C) : Function.Bijective (fun f : X ⟶ R => F.map f.op u) :=
        (Function.bijective_iff_existsUnique _).mpr (hu X)
      obtain ⟨e, _⟩ := (hYoneda R u).mpr hb
      exact CategoryTheory.Functor.IsRepresentable.mk' e
  · intro R S eR eS
    exact ⟨(Yoneda.fullyFaithful (C := C)).preimageIso (eR ≪≫ eS.symm)⟩
