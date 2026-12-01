import OMAStatements.S_mo_444152

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_444152.main := by
  intro J _ C _ F
  constructor
  · intro Z hZ
    have initialOfApex (c : Cone F) (hc : IsInitial c.pt) : IsInitial c :=
      IsInitial.ofUniqueHom
        (fun d => { hom := hc.to d.pt, w := fun _ => hc.hom_ext _ _ })
        (fun _ f => ConeMorphism.ext f _ (hc.hom_ext _ _))
    let c₀ : Cone F :=
      { pt := Z
        π :=
          { app := fun j => hZ.to (F.obj j)
            naturality := by
              intro i j f
              exact hZ.hom_ext _ _ } }
    have hc₀ : IsInitial c₀ := initialOfApex c₀ hZ
    refine ⟨⟨c₀, rfl, ⟨hc₀⟩⟩, fun c => ⟨?_, ?_⟩⟩
    · rintro ⟨hc⟩
      exact ⟨hZ.ofIso ((Cone.forget F).mapIso (hc₀.uniqueUpToIso hc))⟩
    · rintro ⟨hc⟩
      exact ⟨initialOfApex c hc⟩
  · intro Z hZ
    have terminalOfApex (c : Cocone F) (hc : IsTerminal c.pt) : IsTerminal c :=
      IsTerminal.ofUniqueHom
        (fun d => { hom := hc.from d.pt, w := fun _ => hc.hom_ext _ _ })
        (fun _ f => CoconeMorphism.ext f _ (hc.hom_ext _ _))
    let c₀ : Cocone F :=
      { pt := Z
        ι :=
          { app := fun j => hZ.from (F.obj j)
            naturality := by
              intro i j f
              exact hZ.hom_ext _ _ } }
    have hc₀ : IsTerminal c₀ := terminalOfApex c₀ hZ
    refine ⟨⟨c₀, rfl, ⟨hc₀⟩⟩, fun c => ⟨?_, ?_⟩⟩
    · rintro ⟨hc⟩
      exact ⟨hZ.ofIso ((Cocone.forget F).mapIso (hc₀.uniqueUpToIso hc))⟩
    · rintro ⟨hc⟩
      exact ⟨terminalOfApex c hc⟩
