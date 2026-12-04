import OMAStatements.S_mo_421089

open OMA.S_mo_421089
open CategoryTheory CategoryTheory.Limits

universe u v w z

lemma localBijective {C : Type u} {D : Type w}
    [Category.{v} C] [Category.{z} D] {L : C ⥤ D} {R : D ⥤ C}
    (a : L ⊣ R) (S : D) {X Y : C} (f : X ⟶ Y)
    (hf : IsIso (L.map f)) :
    Function.Bijective (fun h : Y ⟶ R.obj S => f ≫ h) := by
  have : IsIso (L.map f) := hf
  constructor
  · intro h k hk
    apply (a.homEquiv Y S).symm.injective
    have hh := congrArg (a.homEquiv X S).symm hk
    rw [a.homEquiv_naturality_left_symm, a.homEquiv_naturality_left_symm] at hh
    exact (cancel_epi (L.map f)).mp hh
  · intro h
    refine ⟨a.homEquiv Y S (inv (L.map f) ≫ (a.homEquiv X S).symm h), ?_⟩
    apply (a.homEquiv X S).symm.injective
    rw [a.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, IsIso.hom_inv_id_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_421089.main := by
  intro C D _ _ _ _ L R a _ _ _
  constructor
  · intro P X Y Z p q f g hp hg
    exact IsPullback.isIso_fst_of_isIso (hp.map L) hg
  · intro T
    constructor
    · rintro ⟨S, ⟨e⟩⟩ X Y f hf
      have h := localBijective a S f hf
      constructor
      · intro m n hmn
        have h' : m ≫ e.inv = n ≫ e.inv := h.1 (by
          simpa only [Category.assoc] using congrArg (fun k => k ≫ e.inv) hmn)
        exact (cancel_mono e.inv).mp h'
      · intro m
        obtain ⟨n, hn⟩ := h.2 (m ≫ e.inv)
        refine ⟨n ≫ e.hom, ?_⟩
        change f ≫ n = m ≫ e.inv at hn
        change f ≫ (n ≫ e.hom) = m
        rw [← Category.assoc, hn, Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro hT
      have : IsIso (L.map (a.unit.app T)) := by
        have h : L.map (a.unit.app T) = inv (a.counit.app (L.obj T)) := by
          apply (cancel_mono (a.counit.app (L.obj T))).mp
          exact (a.left_triangle_components T).trans (IsIso.inv_hom_id _).symm
        rw [h]
        infer_instance
      obtain ⟨s, hs⟩ := (hT (a.unit.app T) inferInstance).2 (𝟙 T)
      change a.unit.app T ≫ s = 𝟙 T at hs
      have h' : s ≫ a.unit.app T = 𝟙 (R.obj (L.obj T)) := by
        apply (localBijective a (L.obj T) (a.unit.app T) inferInstance).1
        change a.unit.app T ≫ (s ≫ a.unit.app T) =
          a.unit.app T ≫ 𝟙 (R.obj (L.obj T))
        rw [← Category.assoc, hs]
        exact (Category.id_comp (a.unit.app T)).trans (Category.comp_id (a.unit.app T)).symm
      exact ⟨L.obj T, ⟨⟨s, a.unit.app T, h', hs⟩⟩⟩
