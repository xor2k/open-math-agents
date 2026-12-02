import OMAStatements.S_mo_321971

open CategoryTheory OMA.S_mo_321971

universe w w'

private theorem faithful_fullOnIsos_of_pseudomonic {C : Type*} [Category* C] {D : Type*}
    [Category* D] (F : C ⥤ D) (h : Pseudomonic.{w, w'} F) : F.Faithful ∧ FullOnIsos F := by
  -- The two lifts place the one-object category in the prescribed universes.
  let X := ULift.{w} (ULiftHom.{w'} (Discrete Unit))
  let : Category.{w'} X := uliftCategory (ULiftHom.{w'} (Discrete Unit))
  let x : X := ULift.up (ULiftHom.objUp ⟨()⟩)
  let K : C ⥤ X ⥤ C := Functor.const X
  obtain ⟨hfaithful, hfull⟩ := h X
  constructor
  · constructor
    intro a b f g hfg
    have hwhisker : Functor.whiskerRight (K.map f) F = Functor.whiskerRight (K.map g) F := by
      ext y
      exact hfg
    exact NatTrans.congr_app (hfaithful (K.obj a) (K.obj b) _ _ hwhisker) x
  · intro a b g
    let e : K.obj a ⋙ F ≅ K.obj b ⋙ F := NatIso.ofComponents (fun _ => g) (by
      intro y z f
      change F.map (𝟙 a) ≫ g.hom = g.hom ≫ F.map (𝟙 b)
      simp)
    obtain ⟨e', he'⟩ := hfull _ _ e
    exact ⟨e'.app x, congrArg (fun η => η.app x) he'⟩

theorem OMA.solution : type_of% @OMA.S_mo_321971.main := by
  intro C hC D hD F
  constructor
  · exact faithful_fullOnIsos_of_pseudomonic F
  · rintro ⟨hfaithful, hfull⟩ X _
    constructor
    · intro G H α β h
      exact ((Functor.whiskeringRight X C D).obj F).map_injective h
    · intro G H e
      choose lift hlift using fun x : X => hfull (G.obj x) (H.obj x) (e.app x)
      have hlift_hom (x : X) : F.map (lift x).hom = e.hom.app x :=
        congrArg Iso.hom (hlift x)
      refine ⟨NatIso.ofComponents lift ?_, ?_⟩
      · intro x y f
        apply F.map_injective
        simpa only [Functor.map_comp, hlift_hom, Functor.comp_map] using e.hom.naturality f
      · apply Iso.ext
        ext x
        exact hlift_hom x
