import OMAStatements.S_mo_427512

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open OMA.S_mo_427512

universe u

noncomputable local instance (G : Type u) : DecidableEq (Additive G) := Classical.decEq _

namespace GradedLineProof

variable (k G : Type u) [Field k]

private def gradedEquiv : GrVec k G ≌ (Discrete (Additive G) ⥤ ModuleCat.{u} k) :=
  piEquivalenceFunctorDiscrete (Additive G) (ModuleCat.{u} k)

private theorem gradedAbelian : Nonempty (Abelian (GrVec k G)) := by
  let e := gradedEquiv k G
  let : Preadditive (GrVec k G) := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  let : HasFiniteProducts (GrVec k G) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact ⟨abelianOfEquivalence e.functor⟩

open GradedObject
variable {k G} [Group G]

private lemma lineZero (i j : Additive G) (h : j ≠ i) : IsZero (line k i j) :=
  (isInitialSingleObjApply i (𝟙_ (ModuleCat.{u} k)) j h).isZero

private noncomputable def lineAt (i : Additive G) :
    line k i i ≅ ModuleCat.of k k :=
  singleObjApplyIso i (𝟙_ (ModuleCat.{u} k))

private lemma simpleLine (i : Additive G) : Simple (line k i) := by
  let : Simple (ModuleCat.of k k) := simple_iff_isSimpleModule.mpr inferInstance
  let : Simple (line k i i) := Simple.of_iso (lineAt (k := k) i)
  constructor
  intro Y f hf
  let e := gradedEquiv k G
  have hm (j : Additive G) : Mono (f j) :=
    (NatTrans.mono_iff_mono_app' _ (e.functor.map f)).mp inferInstance ⟨j⟩
  have hs : IsIso (f i) ↔ f i ≠ 0 := Simple.mono_isIso_iff_nonzero (f i)
  constructor
  · intro hi he
    exact hs.mp inferInstance (congrFun he i)
  · intro hn
    have (j : Additive G) : IsIso (f j) := by
      by_cases hj : j = i
      · subst j
        apply hs.mpr
        intro hz
        apply hn
        apply GradedObject.hom_ext
        intro j
        by_cases hj : j = i
        · subst j
          exact hz
        · exact (lineZero (k := k) i j hj).eq_of_tgt _ _
      · have hz := lineZero (k := k) i j hj
        have hfj : f j = 0 := hz.eq_of_tgt _ _
        have : Mono (0 : Y j ⟶ line k i j) := hfj ▸ hm j
        exact (IsZero.of_mono_zero (Y j) (line k i j)).isIso hz _
    exact GradedObject.isIso_of_isIso_apply f

private noncomputable def lineMap {X : GrVec k G} (i : Additive G) (x : X i) :
    line k i ⟶ X :=
  fun j => if h : j = i then by
    subst j
    exact (lineAt (k := k) i).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k (X i) x)
  else 0

private lemma lineMap_at {X : GrVec k G} (i : Additive G) (x : X i) :
    lineMap i x i = (lineAt (k := k) i).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton k (X i) x) := by
  simp [lineMap]

private lemma exists_line_iso (X : GrVec k G) [Simple X] :
    ∃ i : Additive G, Nonempty (line k i ≅ X) := by
  have hex : ∃ i : Additive G, ∃ x : X i, x ≠ 0 := by
    by_contra! h
    apply id_nonzero X
    apply GradedObject.hom_ext
    intro i
    change 𝟙 (X i) = (0 : X i ⟶ X i)
    ext x
    simpa only [ModuleCat.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h i x
  obtain ⟨i, x, hx⟩ := hex
  let f := lineMap i x
  have hf : f i = (lineAt (k := k) i).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton k (X i) x) := lineMap_at i x
  have (j : Additive G) : Mono (f j) := by
    by_cases hj : j = i
    · subst j
      rw [hf]
      have : Mono (ModuleCat.ofHom (LinearMap.toSpanSingleton k (X i) x)) :=
        (ModuleCat.mono_iff_ker_eq_bot _).mpr (LinearMap.ker_toSpanSingleton k hx)
      infer_instance
    · constructor
      intro Z g h _
      exact (lineZero (k := k) i j hj).eq_of_tgt g h
  have : Mono f := by
    constructor
    intro Z g h he
    apply GradedObject.hom_ext
    intro j
    exact (cancel_mono (f j)).mp (congrFun he j)
  have hn : f ≠ 0 := by
    intro hz
    have hh := congrFun hz i
    change f i = 0 at hh
    rw [hf] at hh
    have hh' : ModuleCat.ofHom (LinearMap.toSpanSingleton k (X i) x) = 0 := by
      apply (cancel_epi (lineAt (k := k) i).hom).mp
      simpa only [comp_zero] using hh
    apply hx
    simpa [LinearMap.toSpanSingleton_apply_one] using
      congrArg (fun m : ModuleCat.of k k ⟶ X i => m.hom 1) hh'
  let : IsIso f := isIso_of_mono_of_nonzero hn
  exact ⟨i, ⟨asIso f⟩⟩

private lemma tensorTermZero (a b p q : Additive G) (h : p ≠ a ∨ q ≠ b) :
    IsZero (line k a p ⊗ line k b q) := by
  rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id]
  rcases h with hp | hq
  · rw [(IsZero.iff_id_eq_zero _).mp (lineZero (k := k) a p hp), MonoidalPreadditive.zero_tensor]
  · rw [(IsZero.iff_id_eq_zero _).mp (lineZero (k := k) b q hq), MonoidalPreadditive.tensor_zero]

private noncomputable def tensorAt (a b : Additive G) :
    GradedObject.Monoidal.tensorObj (line k a) (line k b) (a + b) ≅
      (line k a a ⊗ line k b b) := by
  let d (p q : Additive G) (_ : p + q = a + b) :
      line k a p ⊗ line k b q ⟶ line k a a ⊗ line k b b :=
    if h : p = a ∧ q = b then
      eqToHom (congrArg₂ (fun p q => line k a p ⊗ line k b q) h.1 h.2)
    else 0
  have hd : d a b rfl = 𝟙 _ := by simp [d]
  refine
    { hom := GradedObject.Monoidal.tensorObjDesc d
      inv := GradedObject.Monoidal.ιTensorObj (line k a) (line k b) a b (a + b) rfl
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply GradedObject.Monoidal.tensorObj_ext
    intro p q hpq
    by_cases h : p = a ∧ q = b
    · obtain ⟨rfl, rfl⟩ := h
      rw [← Category.assoc, GradedObject.Monoidal.ι_tensorObjDesc, hd]
      simp
    · exact (tensorTermZero (k := k) a b p q (not_and_or.mp h)).eq_of_src _ _
  · rw [GradedObject.Monoidal.ι_tensorObjDesc, hd]

private noncomputable def lineTensor (a b : Additive G) :
    line k a ⊗ line k b ≅ line k (a + b) := by
  apply GradedObject.isoMk
  intro j
  by_cases hj : j = a + b
  · subst j
    exact tensorAt (k := k) a b ≪≫
      MonoidalCategory.tensorIso (lineAt (k := k) a) (lineAt (k := k) b) ≪≫
      (λ_ (𝟙_ (ModuleCat.{u} k))) ≪≫ (lineAt (k := k) (a + b)).symm
  · have hz : IsZero ((line k a ⊗ line k b) j) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply GradedObject.Monoidal.tensorObj_ext
      intro p q hpq
      have h : ¬ (p = a ∧ q = b) := by
        rintro ⟨rfl, rfl⟩
        exact hj hpq.symm
      exact (tensorTermZero (k := k) a b p q (not_and_or.mp h)).eq_of_src _ _
    exact hz.iso (lineZero (k := k) (a + b) j hj)

end GradedLineProof

open GradedLineProof

theorem OMA.solution : type_of% @OMA.S_mo_427512.main := by
  intro k G _ _
  refine ⟨gradedAbelian k G, ?_⟩
  let f : G →* Skeleton (GrVec k G) :=
    { toFun := fun g => toSkeleton (line k (Additive.ofMul g))
      map_one' := rfl
      map_mul' := fun a b => by
        change toSkeleton (line k (Additive.ofMul a + Additive.ofMul b)) =
          toSkeleton (line k (Additive.ofMul a)) * toSkeleton (line k (Additive.ofMul b))
        rw [← Skeleton.toSkeleton_tensorObj]
        exact congr_toSkeleton_of_iso (lineTensor (Additive.ofMul a) (Additive.ofMul b)).symm }
  refine ⟨f, ?_, fun _ => rfl, ?_⟩
  · intro a b hab
    apply Additive.ofMul.injective
    by_contra h
    change toSkeleton (line k (Additive.ofMul a)) =
      toSkeleton (line k (Additive.ofMul b)) at hab
    let e := (GradedObject.eval (Additive.ofMul a)).mapIso (Skeleton.isoOfEq hab)
    have hz : IsZero (ModuleCat.of k k) :=
      ((lineZero (k := k) (Additive.ofMul b) (Additive.ofMul a) h).of_iso e).of_iso
        (lineAt (k := k) (Additive.ofMul a)).symm
    have hs : Simple (ModuleCat.of k k) := simple_iff_isSimpleModule.mpr inferInstance
    exact id_nonzero (ModuleCat.of k k) ((IsZero.iff_id_eq_zero _).mp hz)
  · intro X
    constructor
    · rintro ⟨g, rfl⟩
      exact (Simple.iff_of_iso (fromSkeletonToSkeletonIso (line k (Additive.ofMul g)))).mpr
        (simpleLine (Additive.ofMul g))
    · intro hs
      obtain ⟨i, ⟨e⟩⟩ := exists_line_iso ((fromSkeleton (GrVec k G)).obj X)
      exact ⟨i.toMul, (congr_toSkeleton_of_iso e).trans (toSkeleton_fromSkeleton_obj X)⟩
