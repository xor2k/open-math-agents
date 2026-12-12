import OMAStatements.S_mo_228315

namespace OMA.S_mo_228315_Proof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_228315

universe u

private lemma isSeparated_of_scheme {k : Type u} [Field k] {Z : Scheme.{u}} [Z.IsSeparated]
    (π : Z ⟶ Spec (CommRingCat.of k)) : IsSeparated π := by
  have : IsSeparated (π ≫ terminal.from (Spec (CommRingCat.of k))) := by
    rw [terminal.comp_from]
    infer_instance
  exact IsSeparated.of_comp π (terminal.from _)

private lemma finite_and_closed_points {k : Type u} [Field k] {F : Scheme.{u}}
    (p : F ⟶ Spec (CommRingCat.of k)) [IsFinite p] :
    Finite F ∧ ∀ pt : F, IsClosed ({pt} : Set F) := by
  have hfin : (p ⁻¹' {default}).Finite := p.finite_preimage_singleton default
  have huniv : (p ⁻¹' {default} : Set F) = Set.univ := by
    ext z
    simp [Subsingleton.elim (p z) default]
  rw [huniv] at hfin
  have : Finite F := Set.finite_univ_iff.mp hfin
  have hdisc : _root_.IsDiscrete (p ⁻¹' {default}) := p.isDiscrete_preimage_singleton default
  rw [huniv] at hdisc
  have : DiscreteTopology F := isDiscrete_univ_iff.mp hdisc
  exact ⟨inferInstance, fun _ => isClosed_discrete _⟩

end OMA.S_mo_228315_Proof

section Solution

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_228315

theorem OMA.solution : type_of% @OMA.S_mo_228315.main := by
  classical
  intro k _ X Y _ _ πX πY _ _ hX hY f U
  dsimp only
  intro hg _ hfin x hx
  have : X.IsSeparated := hX.separated
  have : Y.IsSeparated := hY.separated
  have : IsSeparated πX := OMA.S_mo_228315_Proof.isSeparated_of_scheme πX
  have : IsSeparated πY := OMA.S_mo_228315_Proof.isSeparated_of_scheme πY
  let g := f.toPartialMap
  change g.hom ≫ πX = g.domain.ι ≫ πY at hg
  change IsFinite (g.hom ∣_ U) at hfin
  let F := pullback (g.hom ∣_ U) x
  let p : F ⟶ Spec (CommRingCat.of k) := pullback.snd (g.hom ∣_ U) x
  let i : F ⟶ Y := pullback.fst (g.hom ∣_ U) x ≫ (g.hom ⁻¹ᵁ U).ι ≫ g.domain.ι
  have : IsFinite p := inferInstance
  obtain ⟨hF_fin, hF_closed⟩ := OMA.S_mo_228315_Proof.finite_and_closed_points p
  have hcomm : i ≫ πY = p := by
    dsimp [i, p]
    rw [Category.assoc, Category.assoc, ← hg, ← Category.assoc (g.hom ⁻¹ᵁ U).ι,
      ← morphismRestrict_ι, Category.assoc, ← Category.assoc (pullback.fst _ _),
      pullback.condition, Category.assoc, hx, Category.comp_id]
  have : IsFinite (i ≫ πY) := by
    rw [hcomm]
    infer_instance
  have : IsFinite i := IsFinite.of_comp i πY
  have hi_closed : ∀ pt : F, IsClosed ({i pt} : Set Y) := fun pt => by
    rw [← Set.image_singleton]
    exact i.isClosedMap _ (hF_closed pt)
  have : IsClosedImmersion x := by
    have : IsClosedImmersion (x ≫ (U.ι ≫ πX)) := by
      rw [hx]
      infer_instance
    exact IsClosedImmersion.of_comp x (U.ι ≫ πX)
  have : IsClosedImmersion (pullback.fst (g.hom ∣_ U) x) := inferInstance
  have hi_inj : Function.Injective i := by
    intro a b hab
    have h1 : (pullback.fst (g.hom ∣_ U) x ≫ (g.hom ⁻¹ᵁ U).ι ≫ g.domain.ι) a =
        (pullback.fst (g.hom ∣_ U) x ≫ (g.hom ⁻¹ᵁ U).ι ≫ g.domain.ι) b := hab
    simp only [Scheme.Hom.comp_apply] at h1
    exact (pullback.fst (g.hom ∣_ U) x).isClosedEmbedding.injective
      ((g.hom ⁻¹ᵁ U).ι.isOpenEmbedding.injective
        (g.domain.ι.isOpenEmbedding.injective h1))
  let S : Set (OMA.S_mo_228315.ClosedPoint Y) := { q | q.val ∈ Set.range i }
  have hS_fin : S.Finite :=
    (Set.finite_range i).preimage Subtype.val_injective.injOn
  let valFn : OMA.S_mo_228315.ClosedPoint Y → ℤ :=
    fun q => if h : q.val ∈ Set.range i then (OMA.S_mo_228315.localLength F h.choose : ℤ) else 0
  refine ⟨Finsupp.onFinset hS_fin.toFinset valFn ?_, ?_, ?_⟩
  · intro q hq
    rw [Set.Finite.mem_toFinset]
    by_contra hnot
    exact hq (dif_neg hnot)
  · intro pt
    refine ⟨⟨i pt, hi_closed pt⟩, rfl, ?_⟩
    have hmem : (⟨i pt, hi_closed pt⟩ : OMA.S_mo_228315.ClosedPoint Y).val ∈ Set.range i := ⟨pt, rfl⟩
    change valFn ⟨i pt, hi_closed pt⟩ = _
    dsimp [valFn]
    rw [dif_pos hmem]
    congr 2
    exact hi_inj hmem.choose_spec
  · intro q hq
    change valFn q = 0
    dsimp [valFn]
    exact dif_neg hq

end Solution
