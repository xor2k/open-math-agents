import OMAStatements.S_mo_311332

open CategoryTheory CategoryTheory.Limits Opposite

universe u

private abbrev standardSimplices {ι : Type u} (dim : ι → SimplexCategory) : ι → SSet.{u} :=
  fun i => SSet.stdSimplex.obj (dim i)

private lemma simplex_naturality {X : SSet.{u}} {m n : SimplexCategory} (f : m ⟶ n)
    (k : SSet.stdSimplex.obj n ⟶ X) :
    X.map f.op (SSet.yonedaEquiv k) = SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ k) :=
  uliftYonedaEquiv_naturality k f.op

private lemma simplex_postcomp {X Y : SSet.{u}} {n : SimplexCategory}
    (k : SSet.stdSimplex.obj n ⟶ X) (f : X ⟶ Y) :
    SSet.yonedaEquiv (k ≫ f) = f.app _ (SSet.yonedaEquiv k) :=
  uliftYonedaEquiv_comp k f

/-- As in Omar Antolín-Camarena's comment on MathOverflow 311332, the presented simplicial
set is the coequalizer of the two maps from the coproduct of the relation simplices to
that of the generator simplices. -/
theorem OMA.solution : type_of% @OMA.S_mo_311332.main := by
  intro P
  let generators := standardSimplices P.dim
  let relations := standardSimplices P.arity
  let leftMap : ∐ relations ⟶ ∐ generators :=
    Sigma.desc fun r => SSet.stdSimplex.map (P.lmap r) ≫ Sigma.ι generators (P.left r)
  let rightMap : ∐ relations ⟶ ∐ generators :=
    Sigma.desc fun r => SSet.stdSimplex.map (P.rmap r) ≫ Sigma.ι generators (P.right r)
  let X := coequalizer leftMap rightMap
  let q : ∐ generators ⟶ X := coequalizer.π leftMap rightMap
  let inclusion (g : P.G) : SSet.stdSimplex.obj (P.dim g) ⟶ X := Sigma.ι generators g ≫ q
  have left_ι (r : P.R) : Sigma.ι relations r ≫ leftMap =
      SSet.stdSimplex.map (P.lmap r) ≫ Sigma.ι generators (P.left r) := Sigma.ι_desc _ _
  have right_ι (r : P.R) : Sigma.ι relations r ≫ rightMap =
      SSet.stdSimplex.map (P.rmap r) ≫ Sigma.ι generators (P.right r) := Sigma.ι_desc _ _
  refine ⟨X, fun g => SSet.yonedaEquiv (inclusion g), ?_, ?_⟩
  · intro r
    change X.map (P.lmap r).op (SSet.yonedaEquiv (inclusion (P.left r))) =
      X.map (P.rmap r).op (SSet.yonedaEquiv (inclusion (P.right r)))
    rw [simplex_naturality, simplex_naturality]
    apply congrArg SSet.yonedaEquiv
    dsimp only [inclusion]
    simpa only [← Category.assoc, left_ι, right_ι] using
      congrArg (fun k => Sigma.ι relations r ≫ k) (coequalizer.condition leftMap rightMap)
  · intro Y b hb
    let toY : ∐ generators ⟶ Y := Sigma.desc fun g => SSet.yonedaEquiv.symm (b g)
    have toY_ι (g : P.G) : Sigma.ι generators g ≫ toY =
        SSet.yonedaEquiv.symm (b g) := Sigma.ι_desc _ _
    have h : leftMap ≫ toY = rightMap ≫ toY := by
      apply Sigma.hom_ext
      intro r
      rw [← Category.assoc, ← Category.assoc, left_ι, right_ι,
        Category.assoc, Category.assoc, toY_ι, toY_ι]
      apply SSet.yonedaEquiv.injective
      simpa only [← simplex_naturality, Equiv.apply_symm_apply] using hb r
    let f : X ⟶ Y := coequalizer.desc toY h
    have q_f : q ≫ f = toY := coequalizer.π_desc _ _
    have hf (g : P.G) : f.app _ (SSet.yonedaEquiv (inclusion g)) = b g := by
      rw [← simplex_postcomp]
      dsimp only [inclusion]
      rw [Category.assoc, q_f, toY_ι, Equiv.apply_symm_apply]
    refine ⟨f, hf, ?_⟩
    intro k hk
    apply coequalizer.hom_ext
    change q ≫ k = q ≫ f
    apply Sigma.hom_ext
    intro g
    rw [← Category.assoc, ← Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [simplex_postcomp, simplex_postcomp]
    exact (hk g).trans (hf g).symm
