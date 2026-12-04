import OMAStatements.S_mo_302132

open OMA.S_mo_302132
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.Mo302132

universe u

private noncomputable abbrev doubleDiagram {U Y : Scheme.{u}} (j : U ⟶ Y) :
    WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan U (fun _ : Bool => Y) (fun _ => j)

private instance doubleDiagram_map {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] {a b : WidePushoutShape Bool} (f : a ⟶ b) :
    IsOpenImmersion ((doubleDiagram j).map f) := by
  change WidePushoutShape.Hom a b at f
  cases f with
  | id a =>
      change IsOpenImmersion ((doubleDiagram j).map (𝟙 a))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
  | init i =>
      exact ‹IsOpenImmersion j›

private noncomputable abbrev doubleScheme {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] : Scheme.{u} :=
  colimit (doubleDiagram j)

private noncomputable def chart {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (i : Bool) : Y ⟶ doubleScheme j :=
  colimit.ι (doubleDiagram j) (some i)

private lemma chart_overlap {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (i : Bool) :
    j ≫ chart j i = colimit.ι (doubleDiagram j) none :=
  colimit.w (doubleDiagram j) (WidePushoutShape.Hom.init i)

set_option maxHeartbeats 1000000 in
private noncomputable def doubleCover {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] : (doubleScheme j).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool (fun _ => Y) (chart j)
    (by
      intro x
      obtain ⟨i, y, h⟩ :=
        Scheme.IsLocallyDirected.ι_jointly_surjective (doubleDiagram j) x
      cases i with
      | none =>
          change U at y
          refine ⟨false, j y, ?_⟩
          exact (congrArg (fun f : U ⟶ doubleScheme j => f y)
            (chart_overlap j false)).trans h
      | some i =>
          exact ⟨i, y, h⟩)
    (by
      intro i
      unfold chart
      exact Scheme.IsLocallyDirected.instIsOpenImmersionι (doubleDiagram j) (some i))

private noncomputable def projection {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] : doubleScheme j ⟶ Y :=
  colimit.desc (doubleDiagram j)
    (WidePushoutShape.mkCocone (F := doubleDiagram j) (X := Y)
      j (fun _ => 𝟙 Y) (fun _ => Category.comp_id j))

private lemma chart_projection {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (i : Bool) :
    chart j i ≫ projection j = 𝟙 Y := by
  exact colimit.ι_desc (WidePushoutShape.mkCocone (F := doubleDiagram j) (X := Y)
    j (fun _ => 𝟙 Y) (fun _ => Category.comp_id j)) (some i)

private lemma projection_etale {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] : Etale (projection j) := by
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  apply (IsZariskiLocalAtSource.iff_of_openCover
    (P := @Etale.{u}) (f := projection j) (doubleCover j)).mpr
  intro i
  change Bool at i
  change Etale (chart j i ≫ projection j)
  rw [chart_projection]
  infer_instance

private lemma double_noetherian {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] [AlgebraicGeometry.IsNoetherian Y] :
    AlgebraicGeometry.IsNoetherian (doubleScheme j) := by
  let cover := doubleCover j
  let : Finite cover.I₀ := inferInstanceAs (Finite Bool)
  let : ∀ i : cover.I₀, CompactSpace (cover.X i) :=
    fun _ => ‹AlgebraicGeometry.IsNoetherian Y›.toCompactSpace
  have : IsLocallyNoetherian (doubleScheme j) :=
    (isLocallyNoetherian_iff_openCover cover).mpr
      (fun _ => ‹AlgebraicGeometry.IsNoetherian Y›.toIsLocallyNoetherian)
  have : CompactSpace (doubleScheme j) := Scheme.OpenCover.compactSpace cover
  constructor

private lemma mem_range_of_chart_eq {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (x : Y) (h : chart j false x = chart j true x) :
    x ∈ Set.range j := by
  obtain ⟨k, a, b, y, ha, _⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (doubleDiagram j)
      (i := some false) (j := some true) (xi := x) (xj := x)).mp h
  change WidePushoutShape.Hom k (some false) at a
  change WidePushoutShape.Hom k (some true) at b
  cases a with
  | id => cases b
  | init => exact ⟨y, ha⟩

set_option maxHeartbeats 1000000 in
private lemma closed_range_of_quasiAffine {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (h : (doubleScheme j).IsQuasiAffine) :
    IsClosed (Set.range j) := by
  let : (doubleScheme j).IsQuasiAffine := h
  let l := chart j false
  let r := chart j true
  let e := equalizer.ι l r
  have hagree : j ≫ l = j ≫ r :=
    (chart_overlap j false).trans (chart_overlap j true).symm
  have hrange : Set.range e = Set.range j := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      apply mem_range_of_chart_eq j
      have hz := congrArg (fun f : equalizer l r ⟶ doubleScheme j => f z)
        (equalizer.condition l r)
      simpa only [Scheme.Hom.comp_apply] using hz
    · rintro _ ⟨z, rfl⟩
      refine ⟨equalizer.lift j hagree z, ?_⟩
      change equalizer.ι l r (equalizer.lift j hagree z) = j z
      rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
  rw [← hrange]
  exact (Scheme.Hom.isClosedEmbedding (equalizer.ι l r)).isClosed_range

private abbrev LineRing := Polynomial (ULift.{u} ℚ)

private noncomputable abbrev affineLine : Scheme.{u} :=
  Spec (CommRingCat.of LineRing.{u})

private noncomputable abbrev puncturedLine : (affineLine.{u}).Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : LineRing.{u})

private noncomputable abbrev inclusion : puncturedLine.toScheme ⟶ affineLine.{u} :=
  puncturedLine.ι

private instance inclusion_isOpenImmersion : IsOpenImmersion (inclusion.{u}) :=
  inferInstanceAs (IsOpenImmersion (puncturedLine.{u}).ι)

private noncomputable abbrev doubledLine : Scheme.{u} :=
  doubleScheme (inclusion.{u})

private noncomputable abbrev doubledLineProjection : doubledLine.{u} ⟶ affineLine.{u} :=
  projection (inclusion.{u})

private lemma affineLine_noetherian : IsNoetherian (affineLine.{u}) := by
  change IsNoetherian (Spec (CommRingCat.of LineRing.{u}))
  infer_instance

private lemma affineLine_isAffine : IsAffine (affineLine.{u}) := by
  change IsAffine (Spec (CommRingCat.of LineRing.{u}))
  infer_instance

private lemma doubledLine_noetherian : IsNoetherian (doubledLine.{u}) := by
  have := affineLine_noetherian.{u}
  exact double_noetherian (inclusion.{u})

private lemma doubledLineProjection_etale : Etale (doubledLineProjection.{u}) :=
  projection_etale (inclusion.{u})

set_option maxHeartbeats 1000000 in
private lemma puncturedLine_not_closed :
    ¬ IsClosed (puncturedLine.{u} : Set (affineLine.{u})) := by
  intro hclosed
  have hnonempty : (puncturedLine.{u} : Set (affineLine.{u})).Nonempty := by
    refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum LineRing.{u}), ?_⟩
    change (Polynomial.X : LineRing.{u}) ∉ (⊥ : Ideal LineRing.{u})
    simpa only [Submodule.mem_bot] using
      (Polynomial.X_ne_zero : (Polynomial.X : LineRing.{u}) ≠ 0)
  have hdense : Dense (puncturedLine.{u} : Set (affineLine.{u})) := by
    have : IrreducibleSpace (affineLine.{u}) := by
      change IrreducibleSpace (Spec (CommRingCat.of LineRing.{u}))
      infer_instance
    exact puncturedLine.isOpen.dense hnonempty
  have htop : (puncturedLine.{u} : Set (affineLine.{u})) = Set.univ :=
    hclosed.closure_eq.symm.trans hdense.closure_eq
  let origin : affineLine.{u} :=
    PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ULift.{u} ℚ)) ⟨⊥, Ideal.isPrime_bot⟩
  have horigin : origin ∈ (puncturedLine.{u} : Set (affineLine.{u})) := by
    simp only [htop, Set.mem_univ]
  change (Polynomial.evalRingHom (0 : ULift.{u} ℚ)) Polynomial.X ∉
    (⊥ : Ideal (ULift.{u} ℚ)) at horigin
  exact horigin (by simp)

private lemma doubledLine_not_quasiAffine : ¬ (doubledLine.{u}).IsQuasiAffine := by
  intro h
  apply puncturedLine_not_closed
  rw [← Scheme.Opens.range_ι puncturedLine]
  exact closed_range_of_quasiAffine (inclusion.{u}) h

end OMA.Mo302132

open OMA.Mo302132

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302132.main) := by
  intro h
  exact doubledLine_not_quasiAffine
    (h doubledLine_noetherian affineLine_noetherian affineLine_isAffine
      doubledLineProjection doubledLineProjection_etale)
