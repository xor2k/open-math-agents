import OMAStatements.S_mo_427230

open OMA.S_mo_427230
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_427230.main := by
  intro C _
  have identityColimitIsTerminal [HasColimit (𝟭 C)] :
      IsTerminal (colimit (𝟭 C)) := by
    have hι : colimit.ι (𝟭 C) (colimit (𝟭 C)) = 𝟙 (colimit (𝟭 C)) := by
      apply colimit.hom_ext
      intro j
      change colimit.ι (𝟭 C) j ≫ colimit.ι (𝟭 C) (colimit (𝟭 C)) =
        colimit.ι (𝟭 C) j ≫ 𝟙 (colimit (𝟭 C))
      rw [Category.comp_id]
      exact (colimit.cocone (𝟭 C)).w (colimit.ι (𝟭 C) j)
    apply IsTerminal.ofUniqueHom (fun j => colimit.ι (𝟭 C) j)
    intro j f
    have hf : f = colimit.ι (𝟭 C) j := by
      calc
        f = f ≫ 𝟙 (colimit (𝟭 C)) := (Category.comp_id f).symm
        _ = f ≫ colimit.ι (𝟭 C) (colimit (𝟭 C)) :=
          congrArg (fun k : colimit (𝟭 C) ⟶ colimit (𝟭 C) => f ≫ k) hι.symm
        _ = colimit.ι (𝟭 C) j := (colimit.cocone (𝟭 C)).w f
    first | exact hf | exact hf.symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    letI := h
    exact identityColimitIsTerminal.hasTerminal
  · intro h
    letI := h
    let c : Cocone (𝟭 C) :=
      { pt := ⊤_ C
        ι :=
          { app := fun j => terminal.from j
            naturality := by
              intro i j f
              exact terminalIsTerminal.hom_ext _ _ } }
    refine HasColimit.mk ⟨c, ?_⟩
    refine
      { desc := fun s => s.ι.app (⊤_ C)
        fac := ?_
        uniq := ?_ }
    · intro s j
      change terminal.from j ≫ s.ι.app (⊤_ C) = s.ι.app j
      simpa using s.w (terminal.from j)
    · intro s m hm
      have hh := hm (⊤_ C)
      change terminal.from (⊤_ C) ≫ m = s.ι.app (⊤_ C) at hh
      have hid : terminal.from (⊤_ C) = 𝟙 _ := terminalIsTerminal.hom_ext _ _
      simpa only [hid, Category.id_comp] using hh
  · intro h
    letI := h
    exact ⟨identityColimitIsTerminal⟩
