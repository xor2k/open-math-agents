import OMAStatements.S_mo_426532
open OMA.S_mo_426532
open CategoryTheory Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_426532.main := by
  intro C _ D _ J _ _ L R a I X hDetect hX
  let e (i : I) : coyoneda.obj (op (L.obj (X i))) ≅ R ⋙ coyoneda.obj (op (X i)) :=
    NatIso.ofComponents (fun Y => (a.homEquiv (X i) Y).toIso) (by
      intro Y Y' f
      ext g
      exact a.homEquiv_naturality_right g f)
  constructor
  · intro hR i
    let := hR
    let := hX i
    exact preservesColimitsOfShape_of_natIso (e i).symm
  · intro hLX
    let (i : I) : PreservesColimitsOfShape J (R ⋙ coyoneda.obj (op (X i))) := by
      let := hLX i
      exact preservesColimitsOfShape_of_natIso (e i)
    constructor
    intro K
    constructor
    intro c hc
    let d := colimit.desc (K ⋙ R) (R.mapCocone c)
    have hd (j : J) : colimit.ι (K ⋙ R) j ≫ d = R.map (c.ι.app j) :=
      colimit.ι_desc (R.mapCocone c) j
    have hdIso : IsIso d := by
      refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ hDetect _ _ d ?_
      intro i
      let F := coyoneda.obj (op (X i))
      let hc₁ := isColimitOfPreserves F (colimit.isColimit (K ⋙ R))
      let hc₂ : IsColimit (F.mapCocone (R.mapCocone c)) := isColimitOfPreserves (R ⋙ F) hc
      have heq : F.map d = (hc₁.coconePointUniqueUpToIso hc₂).hom := by
        apply hc₁.hom_ext
        intro j
        change F.map (colimit.ι (K ⋙ R) j) ≫ F.map d =
          F.map (colimit.ι (K ⋙ R) j) ≫ hc₁.desc (F.mapCocone (R.mapCocone c))
        rw [← F.map_comp, hd]
        exact (hc₁.fac (F.mapCocone (R.mapCocone c)) j).symm
      change IsIso (F.map d)
      rw [heq]
      infer_instance
    let i : colimit.cocone (K ⋙ R) ≅ R.mapCocone c := Cocone.ext (asIso d) hd
    exact ⟨IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ R)) i⟩
