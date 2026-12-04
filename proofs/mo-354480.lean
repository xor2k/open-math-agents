import OMAStatements.S_mo_354480

open OMA.S_mo_354480
open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_354480.main := by
  intro C _ D _ L R a Y
  have hfac (X : C) (g : L.obj X ⟶ L.obj Y) (f : X ⟶ Y) :
      L.map f = g ↔ f ≫ a.unit.app Y = a.homEquiv X (L.obj Y) g := by
    have hf : a.homEquiv X (L.obj Y) (L.map f) = f ≫ a.unit.app Y := by
      rw [Adjunction.homEquiv_unit]
      exact (a.unit.naturality f).symm
    rw [← hf]
    exact (a.homEquiv X (L.obj Y)).injective.eq_iff.symm
  have hco (X : C) (g : L.obj X ⟶ L.obj Y) :
      g ≫ L.map (a.unit.app Y) = L.map (a.unit.app X) ≫ L.map (R.map g) ↔
        a.homEquiv X (L.obj Y) g ≫ a.unit.app (R.obj (L.obj Y)) =
          a.homEquiv X (L.obj Y) g ≫ R.map (L.map (a.unit.app Y)) := by
    have hleft :
        a.homEquiv X (L.obj (R.obj (L.obj Y))) (g ≫ L.map (a.unit.app Y)) =
          a.homEquiv X (L.obj Y) g ≫ R.map (L.map (a.unit.app Y)) := by
      simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    have hright :
        a.homEquiv X (L.obj (R.obj (L.obj Y)))
            (L.map (a.unit.app X) ≫ L.map (R.map g)) =
          a.homEquiv X (L.obj Y) g ≫ a.unit.app (R.obj (L.obj Y)) := by
      calc
        _ = a.unit.app X ≫ (L ⋙ R).map (a.unit.app X ≫ R.map g) := by
          rw [Adjunction.homEquiv_unit, ← L.map_comp]
          rfl
        _ = (a.unit.app X ≫ R.map g) ≫ a.unit.app (R.obj (L.obj Y)) :=
          (a.unit.naturality (a.unit.app X ≫ R.map g)).symm
        _ = _ := by rw [Adjunction.homEquiv_unit]
    constructor
    · intro h
      rw [← hright, ← hleft, h]
    · intro h
      apply (a.homEquiv X (L.obj (R.obj (L.obj Y)))).injective
      rw [hleft, hright, h]
  constructor
  · rintro ⟨hl⟩ X g hg
    let s := Fork.ofι (a.homEquiv X (L.obj Y) g) ((hco X g).mp hg)
    have hs : hl.lift s ≫ a.unit.app Y = a.homEquiv X (L.obj Y) g :=
      hl.fac s WalkingParallelPair.zero
    refine ⟨hl.lift s, (hfac X g _).mpr hs, ?_⟩
    intro m hm
    apply Fork.IsLimit.hom_ext hl
    change m ≫ a.unit.app Y = hl.lift s ≫ a.unit.app Y
    rw [hs]
    exact (hfac X g m).mp hm
  · intro h
    refine ⟨Fork.IsLimit.mk' (unitFork a Y) ?_⟩
    intro s
    let g := (a.homEquiv s.pt (L.obj Y)).symm s.ι
    have hg : a.homEquiv s.pt (L.obj Y) g = s.ι :=
      (a.homEquiv s.pt (L.obj Y)).apply_symm_apply s.ι
    have hc : g ≫ L.map (a.unit.app Y) =
        L.map (a.unit.app s.pt) ≫ L.map (R.map g) := by
      apply (hco s.pt g).mpr
      rw [hg]
      exact s.condition
    let f := Classical.choose (h s.pt g hc)
    have hspec : L.map f = g ∧ ∀ m : s.pt ⟶ Y, L.map m = g → m = f :=
      Classical.choose_spec (h s.pt g hc)
    refine ⟨f, ?_, ?_⟩
    · exact ((hfac s.pt g f).mp hspec.1).trans hg
    · intro m hm
      apply hspec.2 m
      apply (hfac s.pt g m).mpr
      rw [hg]
      exact hm
