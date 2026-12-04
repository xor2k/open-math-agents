import OMAStatements.S_mo_297958
open OMA.S_mo_297958
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite

universe u

namespace MO297958

abbrev K := ULift.{u} (ZMod 2)
abbrev R : CommRingCat.{u} := CommRingCat.of K
noncomputable abbrev A : CommRingCat.{u} := CommRingCat.of (MvPolynomial ℕ K)
noncomputable abbrev S : Scheme.{u} := Spec R
noncomputable abbrev Q : Over S.{u} :=
  Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K.{u} →+* MvPolynomial ℕ K.{u})))

noncomputable def sections {X : Scheme.{u}} {B : CommRingCat.{u}}
    (f : X ⟶ Spec B) : B ⟶ Scheme.Γ.obj (op X) :=
  ((ΓSpec.adjunction.homEquiv X (op B)).symm f).unop

lemma sections_comp {X Y : Scheme.{u}} {B : CommRingCat.{u}}
    (g : X ⟶ Y) (f : Y ⟶ Spec B) :
    sections (g ≫ f) = sections f ≫ Scheme.Γ.map g.op := by
  unfold sections
  rw [Adjunction.homEquiv_naturality_left_symm]
  rfl

lemma sections_spec {X : Scheme.{u}} {B D : CommRingCat.{u}}
    (f : X ⟶ Spec D) (b : B ⟶ D) :
    sections (f ≫ Spec.map b) = b ≫ sections f := by
  unfold sections
  change ((ΓSpec.adjunction.homEquiv X (op B)).symm (f ≫ Scheme.Spec.map b.op)).unop = _
  rw [Adjunction.homEquiv_naturality_right_symm]
  rfl

noncomputable def coords {X : Over S.{u}} (f : X ⟶ Q.{u})
    (i : ℕ) : Scheme.Γ.obj (op X.left) :=
  (sections f.left).hom (MvPolynomial.X i)

lemma coords_inj {X : Over S.{u}} :
    Function.Injective (coords (X := X)) := by
  intro f g h
  apply Over.OverMorphism.ext
  have hc : sections f.left = sections g.left := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      have hf := congrArg (fun z => sections z) (Over.w f)
      have hg := congrArg (fun z => sections z) (Over.w g)
      change sections (f.left ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C)) = _ at hf
      change sections (g.left ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C)) = _ at hg
      rw [sections_spec] at hf hg
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hf.trans hg.symm)) r
    · intro i
      exact congrFun h i
  exact (ΓSpec.adjunction.homEquiv X.left (op A)).symm.injective
    (Quiver.Hom.unop_inj hc)

lemma sections_homEquiv {X : Scheme.{u}} {B : CommRingCat.{u}}
    (b : B ⟶ Scheme.Γ.obj (op X)) :
    sections (ΓSpec.adjunction.homEquiv X (op B) b.op) = b := by
  unfold sections
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def point {X : Over S.{u}} (v : ℕ → Scheme.Γ.obj (op X.left)) :
    X ⟶ Q.{u} := by
  let b : A ⟶ Scheme.Γ.obj (op X.left) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (sections X.hom).hom v)
  let f := ΓSpec.adjunction.homEquiv X.left (op A) b.op
  have hf : sections f = b := by
    exact sections_homEquiv b
  refine Over.homMk f ?_
  apply (ΓSpec.adjunction.homEquiv X.left (op R)).symm.injective
  apply Quiver.Hom.unop_inj
  change sections (f ≫ Q.hom) = sections X.hom
  change sections (f ≫ Spec.map _) = sections X.hom
  rw [sections_spec, hf]
  ext r
  exact MvPolynomial.eval₂_C _ _ _

@[simp] lemma coords_point {X : Over S.{u}} (v : ℕ → Scheme.Γ.obj (op X.left)) (i : ℕ) :
    coords (point v) i = v i := by
  change (sections (ΓSpec.adjunction.homEquiv X.left (op A)
    (CommRingCat.ofHom (MvPolynomial.eval₂Hom (sections X.hom).hom v)).op)).hom
      (MvPolynomial.X i) = v i
  rw [sections_homEquiv]
  exact MvPolynomial.eval₂_X _ _ _

lemma coords_comp {X Y : Over S.{u}} (g : X ⟶ Y) (f : Y ⟶ Q.{u}) (i : ℕ) :
    coords (g ≫ f) i = (Scheme.Γ.map g.left.op).hom (coords f i) := by
  change (sections (g.left ≫ f.left)).hom _ = _
  rw [sections_comp]
  rfl

noncomputable def addMap : Q.{u} ⊗ Q.{u} ⟶ Q.{u} :=
  point (fun i => coords (fst _ _) i + coords (snd _ _) i)

noncomputable def zeroMap : 𝟙_ (Over S.{u}) ⟶ Q.{u} :=
  point (fun _ => 0)

noncomputable def negMap : Q.{u} ⟶ Q.{u} :=
  point (fun i => -coords (𝟙 Q) i)

@[simp] lemma coords_addMap {X : Over S.{u}} (f : X ⟶ Q ⊗ Q) (i : ℕ) :
    coords (f ≫ addMap) i = coords (f ≫ fst _ _) i + coords (f ≫ snd _ _) i := by
  rw [coords_comp, addMap, coords_point, map_add, coords_comp f (fst _ _),
    coords_comp f (snd _ _)]

@[simp] lemma coords_zeroMap {X : Over S.{u}} (f : X ⟶ 𝟙_ (Over S)) (i : ℕ) :
    coords (f ≫ zeroMap) i = 0 := by
  rw [coords_comp, zeroMap, coords_point, map_zero]

@[simp] lemma coords_negMap {X : Over S.{u}} (f : X ⟶ Q) (i : ℕ) :
    coords (f ≫ negMap) i = -coords f i := by
  rw [coords_comp, negMap, coords_point, map_neg, ← coords_comp, Category.comp_id]

noncomputable instance : MonObj Q.{u} where
  one := zeroMap
  mul := addMap
  one_mul := by
    change (zeroMap ▷ Q) ≫ addMap = snd _ _
    apply coords_inj
    funext i
    simp
    exact zero_add _
  mul_one := by
    change (Q ◁ zeroMap) ≫ addMap = fst _ _
    apply coords_inj
    funext i
    simp
    exact add_zero _
  mul_assoc := by
    apply coords_inj
    funext i
    rw [← Category.assoc]
    simp only [coords_addMap]
    simp only [Category.assoc]
    simp
    rw [← Category.assoc (α_ Q Q Q).hom (snd Q (Q ⊗ Q)) addMap]
    simp only [coords_addMap]
    simp
    exact add_assoc _ _ _

noncomputable instance : GrpObj Q.{u} where
  inv := negMap
  left_inv := by
    change lift negMap (𝟙 Q) ≫ addMap = toUnit Q ≫ zeroMap
    apply coords_inj
    funext i
    have hn := coords_negMap (𝟙 Q) i
    simp only [Category.id_comp] at hn
    simp only [coords_addMap, lift_fst, lift_snd, coords_zeroMap]
    rw [hn, neg_add_cancel]
  right_inv := by
    change lift (𝟙 Q) negMap ≫ addMap = toUnit Q ≫ zeroMap
    apply coords_inj
    funext i
    have hn := coords_negMap (𝟙 Q) i
    simp only [Category.id_comp] at hn
    simp only [coords_addMap, lift_fst, lift_snd, coords_zeroMap]
    rw [hn, add_neg_cancel]

lemma not_linear : ¬ IsLinear Q.{u} := by
  classical
  rintro ⟨n, ρ, _, hinj⟩
  let e := Scheme.ΓSpecIso R.{u}
  have he : Function.Injective e.hom.hom := by
    intro x y h
    have k := congrArg e.inv.hom h
    change e.inv.hom (e.hom.hom x) = e.inv.hom (e.hom.hom y) at k
    simpa using k
  let : Finite (Scheme.Γ.obj (op S.{u})) := Finite.of_injective e.hom.hom he
  have h01 : (1 : Scheme.Γ.obj (op S.{u})) ≠ 0 := by
    intro h
    have h' := congrArg e.hom.hom h
    change e.hom.hom 1 = e.hom.hom 0 at h'
    rw [map_one, map_zero] at h'
    exact one_ne_zero h'
  let f : ℕ → overPoints Q.{u} (𝟙 S.{u}) :=
    fun m => point (fun i => if m = i then 1 else 0)
  have hf : Function.Injective f := by
    intro m k h
    by_contra hmk
    have h' := congrArg (fun z => coords z k) h
    change coords (point (fun i => if m = i then 1 else 0)) k =
      coords (point (fun i => if k = i then 1 else 0)) k at h'
    rw [coords_point, coords_point, if_neg hmk, if_pos rfl] at h'
    exact h01 h'.symm
  have hj : Function.Injective (ρ (𝟙 S)) := fun _ _ h => hinj (𝟙 S) _ _ h
  have : Finite ℕ := Finite.of_injective _ (hj.comp hf)
  exact not_finite ℕ

end MO297958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297958.main) := by
  classical
  intro h
  let U := 𝟙_ (Over MO297958.S)
  let π : U ⟶ MO297958.Q := η[MO297958.Q]
  have hU (X : Over MO297958.S) : Subsingleton (X ⟶ U) :=
    ⟨fun a b => isTerminalTensorUnit.hom_ext a b⟩
  refine MO297958.not_linear (h MO297958.S U U MO297958.Q (𝟙 U) π ?_ ?_ ?_ ?_ ?_)
  · change IsClosedImmersion (𝟙 U.left)
    infer_instance
  · intro T t g k
    exact (hU _).elim _ _
  · apply Flat.SpecMap_iff.mpr
    exact RingHom.Flat.of_isField (Field.toIsField _) _
  · constructor
    · change 𝟙 U ≫ π = toUnit U ≫ π
      rw [(hU U).elim (𝟙 U) (toUnit U)]
    · intro T t g _
      exact ⟨g, Category.comp_id _, fun k _ => (hU _).elim _ _⟩
  · refine ⟨1, fun _ _ => 1, ?_, ?_⟩
    · intros
      exact (_root_.mul_one _).symm
    · intros
      exact (hU _).elim _ _
