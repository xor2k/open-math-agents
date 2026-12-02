import OMAStatements.S_mo_374323

open CategoryTheory CategoryTheory.Limits Opposite Simplicial HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen OMA.S_mo_374323

universe u

-- The zeroth degeneracy lifts each simplex along the décalage projection.
private lemma liftSimplex {B : SSet.{u}} {n : ℕ} (b : Δ[n] ⟶ B) :
    ∃ c : Δ[n] ⟶ decalage B, c ≫ decalageProjection B = b := by
  let x := SSet.yonedaEquiv b
  let y : (decalage B).obj (op ⦋n⦌) := B.map (SimplexCategory.σ (0 : Fin (n + 1))).op x
  refine ⟨SSet.yonedaEquiv.symm y, ?_⟩
  rw [SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv.symm_apply_apply b]
  congr 1
  change B.map (SimplexCategory.δ (0 : Fin (n + 2))).op
    (B.map (SimplexCategory.σ (0 : Fin (n + 1))).op x) = x
  rw [← types_comp_apply, ← B.map_comp, ← op_comp]
  have h : SimplexCategory.δ (0 : Fin (n + 2)) ≫
      SimplexCategory.σ (0 : Fin (n + 1)) = 𝟙 ⦋n⦌ :=
    SimplexCategory.δ_comp_σ_self
  simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_374323.main := by
  intro X B F f _ hF ⟨e, he⟩
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A D j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro a b sq
  obtain ⟨c, hc⟩ := liftSimplex b
  let p := decalageProjection B
  let g : (Λ[n + 1, i] : SSet) ⟶ pullback p f :=
    pullback.lift (Λ[n + 1, i].ι ≫ c) a (by rw [Category.assoc, hc]; exact sq.w.symm)
  have hg : (g ≫ e.inv) ≫ prod.fst = Λ[n + 1, i].ι ≫ c := by
    rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
    exact pullback.lift_fst _ _ _
  obtain ⟨v, hv⟩ := SSet.KanComplex.hornFilling (g ≫ e.inv ≫ prod.snd)
  have hprod : Λ[n + 1, i].ι ≫ prod.lift c v = g ≫ e.inv := by
    apply prod.hom_ext
    · simpa only [Category.assoc, prod.lift_fst] using hg.symm
    · simpa only [Category.assoc, prod.lift_snd] using hv.symm
  refine CommSq.HasLift.mk' ⟨prod.lift c v ≫ e.hom ≫ pullback.snd p f, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, hprod]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact pullback.lift_snd _ _ _
  · simp only [Category.assoc]
    rw [← pullback.condition, ← Category.assoc e.hom, he, prod.lift_fst_assoc, hc]
