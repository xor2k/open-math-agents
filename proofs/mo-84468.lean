import OMAStatements.S_mo_84468
open OMA.S_mo_84468
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace MO84468

section Representability

variable {C : Type (u+1)} [Category.{u} C]
variable {H G : Cᵒᵖ ⥤ Type u} {X : C}

lemma representableRetract [HasEqualizers C] (h : H.RepresentableBy X)
    (s : G ⟶ H) (r : H ⟶ G) (hr : s ≫ r = 𝟙 G) :
    ∃ B : C, Nonempty (G.RepresentableBy B) ∧
      ∃ i : B ⟶ X, ∃ p : X ⟶ B, i ≫ p = 𝟙 B := by
  let d : H ⟶ H := r ≫ s
  let e : X ⟶ X := h.homEquiv.symm (d.app _ (h.homEquiv (𝟙 X)))
  have he {Y : C} (f : Y ⟶ X) :
      h.homEquiv (f ≫ e) = d.app _ (h.homEquiv f) := by
    rw [h.homEquiv_comp]
    have hn := d.naturality_apply f.op (h.homEquiv (𝟙 X))
    rw [← h.homEquiv_comp, Category.comp_id] at hn
    simpa only [e, Equiv.apply_symm_apply] using hn.symm
  have hd (Y : Cᵒᵖ) (x : G.obj Y) : r.app Y (s.app Y x) = x := by
    exact ConcreteCategory.congr_hom (congrArg (fun t : G ⟶ G => t.app Y) hr) x
  have hee : e ≫ e = e := by
    apply h.homEquiv.injective
    rw [he]
    simp [e, d, hd]
  let B := equalizer e (𝟙 X)
  let i : B ⟶ X := equalizer.ι _ _
  have hi : i ≫ e = i := by simpa [i] using equalizer.condition e (𝟙 X)
  let p : X ⟶ B := equalizer.lift e (by simpa using hee)
  have hp : i ≫ p = 𝟙 B := by
    apply (cancel_mono i).mp
    simpa [p, i] using hi
  refine ⟨B, ⟨?_⟩, i, p, hp⟩
  let liftBack {Y : C} (x : G.obj (Opposite.op Y)) : Y ⟶ B :=
    equalizer.lift (h.homEquiv.symm (s.app _ x)) (by
      simp only [Category.comp_id]
      apply h.homEquiv.injective
      rw [he, Equiv.apply_symm_apply]
      simp [d, hd])
  refine
    { homEquiv := fun {Y} =>
        { toFun := fun f => r.app _ (h.homEquiv (f ≫ i))
          invFun := liftBack
          left_inv := ?_
          right_inv := ?_ }
      homEquiv_comp := ?_ }
  · intro f
    apply (cancel_mono i).mp
    have hh := he (f ≫ i)
    rw [Category.assoc, hi] at hh
    simp only [liftBack, i, equalizer.lift_ι]
    apply h.homEquiv.injective
    simpa [d] using hh.symm
  · intro x
    simp [liftBack, i, hd]
  · intro Y Z f g
    change r.app _ (h.homEquiv ((f ≫ g) ≫ i)) = G.map f.op (r.app _ (h.homEquiv (g ≫ i)))
    rw [Category.assoc, h.homEquiv_comp]
    exact r.naturality_apply f.op (h.homEquiv (g ≫ i))

end Representability

end MO84468

namespace MO84468

lemma fractionalSplit {R L : Type u} [CommRing R] [Field L] [IsDedekindDomain R]
    [Algebra R L] [IsFractionRing R L] (P : FractionalIdeal (nonZeroDivisors R) L) :
    ∃ (n : ℕ) (s : ↥(P : Submodule R L) →ₗ[R] (Fin n → R))
      (g : (Fin n → R) →ₗ[R] ↥(P : Submodule R L)), g.comp s = LinearMap.id := by
  classical
  by_cases hp : P = 0
  · subst P
    refine ⟨0, 0, 0, ?_⟩
    ext x
    have hx : (x : L) ∈ (⊥ : Submodule R L) := by simpa using x.property
    simpa [eq_comm] using hx
  let M := ↥(P : Submodule R L)
  have : Module.Finite R M := Module.Finite.of_fg (P.fg_of_isNoetherianRing le_rfl)
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  have hP : P * P⁻¹ = 1 := mul_inv_cancel₀ hp
  have ho : (1 : L) ∈ (P : Submodule R L) * (P⁻¹ : FractionalIdeal _ L).coeToSubmodule := by
    rw [← FractionalIdeal.coe_mul, hP]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  let C (x : L) : Prop := ∃ (a : R) (s : M →ₗ[R] Fin n → R),
    algebraMap R L a = x ∧ g.comp s = a • LinearMap.id
  have hC : C 1 := by
    refine Submodule.mul_induction_on ho ?_ ?_
    · intro x hx y hy
      have hyx (z : M) : y * (z : L) ∈ (1 : FractionalIdeal (nonZeroDivisors R) L) := by
        rw [mul_comm, ← hP]
        exact FractionalIdeal.mul_mem_mul z.property hy
      let l : M →ₗ[R] L :=
        { toFun := fun z => y * (z : L)
          map_add' := by intro a b; change y * ((a : L) + (b : L)) = _; exact mul_add ..
          map_smul' := by intro a b; change y * (a • (b : L)) = a • (y * (b : L)); simp only [Algebra.smul_def]; ring }
      let j : R →ₗ[R] L := Algebra.linearMap R L
      have hj : Function.Injective j := IsFractionRing.injective R L
      let v : M →ₗ[R] R :=
        (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp
          (l.codRestrict j.range (fun z => (FractionalIdeal.mem_one_iff _).mp (hyx z)))
      have hv (z : M) : algebraMap R L (v z) = y * (z : L) :=
        congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply
          (l.codRestrict j.range (fun z => (FractionalIdeal.mem_one_iff _).mp (hyx z)) z))
      let a : M := ⟨x, hx⟩
      obtain ⟨w, hw⟩ := hg a
      refine ⟨v a, v.smulRight w, by rw [hv]; exact mul_comm _ _, ?_⟩
      ext z
      change ((g (v z • w) : M) : L) = v a • (z : L)
      rw [map_smul, hw]
      change v z • x = _
      simp only [Algebra.smul_def]
      rw [hv, hv]
      change (y * (z : L)) * x = (y * x) * (z : L)
      ring
    · rintro x y ⟨a, s, ha, hs⟩ ⟨b, t, hb, ht⟩
      exact ⟨a+b, s+t, by rw [map_add, ha, hb],
        by rw [LinearMap.comp_add, hs, ht, add_smul]⟩
  obtain ⟨a, s, ha, hs⟩ := hC
  have ha1 : a = 1 := IsFractionRing.injective R L (ha.trans (map_one _).symm)
  exact ⟨n, s, g, by simpa [ha1] using hs⟩

end MO84468

namespace MO84468

lemma integralRetract {X Y : Scheme.{u}} (i : Y ⟶ X) (p : X ⟶ Y)
    (h : i ≫ p = 𝟙 Y) [AlgebraicGeometry.IsIntegral X] : AlgebraicGeometry.IsIntegral Y := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · have hs : Function.Surjective p := fun y => ⟨i y, by
      rw [← Scheme.Hom.comp_apply, h]; rfl⟩
    rw [irreducibleSpace_def]
    simpa [Set.image_univ, Set.range_eq_univ.mpr hs] using
      (IrreducibleSpace.isIrreducible_univ X).image p p.continuous.continuousOn
  · constructor
    intro U
    apply isReduced_of_injective (p.app U).hom
    intro a b hab
    have : IsIso (i ≫ p) := by rw [h]; infer_instance
    apply (asIso ((i ≫ p).app U)).commRingCatIsoToRingEquiv.injective
    exact congrArg (fun z => i.app _ z) hab

lemma geometryRetract {S : Scheme.{u}} {X Y : Over S} (i : Y ⟶ X) (p : X ⟶ Y)
    (h : i ≫ p = 𝟙 Y) [IsProper X.hom] [GeometricallyIntegral X.hom] :
    IsProper Y.hom ∧ GeometricallyIntegral Y.hom := by
  have hh : i.left ≫ p.left = 𝟙 Y.left := congrArg (fun f : Y ⟶ Y => f.left) h
  have : IsSeparated (p.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated p.left := IsSeparated.of_comp p.left Y.hom
  have : IsClosedImmersion (i.left ≫ p.left) := by rw [hh]; infer_instance
  have : IsClosedImmersion i.left := IsClosedImmersion.of_comp i.left p.left
  constructor
  · rw [← Over.w i]
    infer_instance
  · constructor
    intro K _ g Z a b hs
    let l := pullback.map Y.hom g X.hom g i.left (𝟙 _) (𝟙 _) (by simp) (by simp)
    let r := pullback.map X.hom g Y.hom g p.left (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hret : l ≫ r = 𝟙 _ := by
      apply pullback.hom_ext
      · simp only [l, r, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc,
          Category.id_comp, Category.assoc, hh, Category.comp_id]
      · simp only [l, r, pullback.map, pullback.lift_snd,
          Category.assoc, Category.id_comp, Category.comp_id]
    have : AlgebraicGeometry.IsIntegral (pullback X.hom g) :=
      GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
    have := integralRetract l r hret
    exact AlgebraicGeometry.IsIntegral.of_isIso hs.isoPullback.inv

lemma geometryProd {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ Spec (CommRingCat.of k))
    [IsProper f] [IsProper g] [GeometricallyIntegral f] [GeometricallyIntegral g] :
    GeometricallyIntegral (pullback.fst f g ≫ f) := by
  constructor
  intro K _ h Z a b hs
  have : IsLocallyNoetherian (pullback f h) :=
    instIsLocallyNoetherianPullbackSchemeOfLocallyOfFiniteType f h
  have : AlgebraicGeometry.IsIntegral (pullback f h) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  let e := hs.isoPullback ≪≫ (pullbackRightPullbackFstIso f h (pullback.fst f g)).symm ≪≫
      pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso f g (pullback.fst f h)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.fst f h ≫ f) g) := inferInstance
  exact AlgebraicGeometry.IsIntegral.of_isIso e.inv

end MO84468

namespace MO84468

def powerPoints {C : Type (u+1)} [Category.{u} C] (n : ℕ) (H : Cᵒᵖ ⥤ Type u) :
    Cᵒᵖ ⥤ Type u where
  obj T := Fin n → H.obj T
  map f := ↾fun a j => H.map f (a j)
  map_id T := by ext a j; simp
  map_comp f g := by ext a j; simp

def powerIso {C : Type (u+1)} [Category.{u} C] {H G : Cᵒᵖ ⥤ Type u}
    (n : ℕ) (e : H ≅ G) : powerPoints n H ≅ powerPoints n G :=
  NatIso.ofComponents (fun T => Equiv.toIso (Equiv.piCongrRight fun _ : Fin n => (e.app T).toEquiv))
    (by intro X Y f; ext a; funext j; exact e.hom.naturality_apply f (a j))

set_option maxHeartbeats 2000000 in
lemma powerGeometry {k : Type u} [Field k] (A : Over (Spec (CommRingCat.of k)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] (n : ℕ) :
    ∃ B : Over (Spec (CommRingCat.of k)), IsProper B.hom ∧ GeometricallyIntegral B.hom ∧
      Nonempty ((powerPoints n (yoneda.obj A)).RepresentableBy B) := by
  let S := Spec (CommRingCat.of k)
  induction n with
  | zero =>
    have h : GeometricallyIntegral (𝟙 S) := by
      constructor
      intro K _ g Z a b hs
      have : IsIso b := hs.isIso_snd_of_isIso
      exact AlgebraicGeometry.IsIntegral.of_isIso (inv b)
    refine ⟨Over.mk (𝟙 S), inferInstanceAs (IsProper (𝟙 S)), h, ⟨?_⟩⟩
    refine
      { homEquiv := fun {T} =>
          { toFun := fun _ j => Fin.elim0 j
            invFun := fun _ => Over.homMk T.hom (by simp)
            left_inv := fun f => by ext1; simpa using (Over.w f).symm
            right_inv := fun _ => funext (fun j => j.elim0) }
        homEquiv_comp := fun _ _ => funext (fun j => j.elim0) }
  | succ n ih =>
    obtain ⟨B, hp, hg, ⟨hB⟩⟩ := ih
    let D : Over S := Over.mk (pullback.fst A.hom B.hom ≫ A.hom)
    let a : D ⟶ A := Over.homMk (pullback.fst A.hom B.hom) rfl
    let b : D ⟶ B := Over.homMk (pullback.snd A.hom B.hom) pullback.condition.symm
    let l {T : Over S} (p : T ⟶ A) (q : T ⟶ B) : T ⟶ D :=
      Over.homMk (pullback.lift p.left q.left ((Over.w p).trans (Over.w q).symm)) (by
        change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ A.hom = T.hom
        rw [← Category.assoc, pullback.lift_fst, Over.w])
    have la {T : Over S} (p : T ⟶ A) (q : T ⟶ B) : l p q ≫ a = p := by
      ext1
      exact pullback.lift_fst _ _ _
    have lb {T : Over S} (p : T ⟶ A) (q : T ⟶ B) : l p q ≫ b = q := by
      ext1
      exact pullback.lift_snd _ _ _
    let E₀ (T : Over S) : (T ⟶ B) ≃ (Fin n → (T ⟶ A)) := hB.homEquiv
    let E (T : Over S) : (T ⟶ D) ≃ (Fin (n+1) → (T ⟶ A)) :=
      { toFun := fun f => Fin.cons (f ≫ a) (E₀ T (f ≫ b))
        invFun := fun v => l (v 0) ((E₀ T).symm (fun j => v j.succ))
        left_inv := by
          intro f
          let v : Fin (n+1) → (T ⟶ A) := Fin.cons (f ≫ a) (E₀ T (f ≫ b))
          change l (v 0) ((E₀ T).symm (fun j => v j.succ)) = f
          dsimp only [v]
          simp only [Fin.cons_zero, Fin.cons_succ, Equiv.symm_apply_apply]
          ext1
          apply pullback.hom_ext
          · exact congrArg (fun m => Over.Hom.left m) (la (f ≫ a) (f ≫ b))
          · exact congrArg (fun m => Over.Hom.left m) (lb (f ≫ a) (f ≫ b))
        right_inv := by
          intro v
          funext j
          refine Fin.cases ?_ (fun j => ?_) j
          · exact la _ _
          · let m : T ⟶ D := l (v 0) ((E₀ T).symm (fun j => v j.succ))
            let w : Fin (n+1) → (T ⟶ A) := Fin.cons (m ≫ a) (E₀ T (m ≫ b))
            change w j.succ = v j.succ
            dsimp only [w, m]
            simp only [Fin.cons_succ, lb, Equiv.apply_symm_apply] }
    refine ⟨D, ?_, geometryProd A.hom B.hom, ⟨⟨E _, ?_⟩⟩⟩
    · change IsProper (pullback.fst A.hom B.hom ≫ A.hom)
      infer_instance
    · intro T W f g
      change E T (f ≫ g) = (fun j => f ≫ E W g j)
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · change (f ≫ g) ≫ a = f ≫ g ≫ a
        exact Category.assoc f g a
      · change hB.homEquiv ((f ≫ g) ≫ b) j =
          f ≫ hB.homEquiv (g ≫ b) j
        rw [Category.assoc, hB.homEquiv_comp]
        rfl

end MO84468

namespace MO84468

section Tensors

variable {C : Type (u+1)} [Category.{u} C]
variable {R : Type u} [CommRing R]
variable (F : Cᵒᵖ ⥤ ModuleCat.{u} R)
variable {M N Q : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q]

abbrev tenPoints (M : Type u) [AddCommGroup M] [Module R M] : Cᵒᵖ ⥤ Type u :=
  F ⋙ MonoidalCategory.tensorRight (ModuleCat.of R M) ⋙ forget (ModuleCat R)

def tenMap (s : M →ₗ[R] N) : tenPoints F M ⟶ tenPoints F N where
  app T := ↾(TensorProduct.map (LinearMap.id : F.obj T →ₗ[R] F.obj T) s)
  naturality {X Y} f := by
    ext z
    change TensorProduct.map LinearMap.id s (TensorProduct.map (F.map f).hom LinearMap.id z) =
      TensorProduct.map (F.map f).hom LinearMap.id (TensorProduct.map LinearMap.id s z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add z w hz hw => simp [hz, hw]

lemma tenSplit (s : M →ₗ[R] N) (g : N →ₗ[R] M) (h : g.comp s = LinearMap.id) :
    tenMap F s ≫ tenMap F g = 𝟙 (tenPoints F M) := by
  ext T z
  change TensorProduct.map LinearMap.id g (TensorProduct.map LinearMap.id s z) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hy : g (s y) = y := DFunLike.congr_fun h y
    simp [hy]
  | add z w hz hw => simp [hz, hw]

def tenFreeIso (n : ℕ) :
    tenPoints F (Fin n → R) ≅ powerPoints n (F ⋙ forget (ModuleCat R)) :=
  NatIso.ofComponents (fun T => Equiv.toIso
    (TensorProduct.piScalarRight R R (F.obj T) (Fin n)).toEquiv) (by
      intro X Y f
      ext z
      funext j
      let l := (F.map f).hom
      let ex := TensorProduct.piScalarRight R R (F.obj X) (Fin n)
      let ey := TensorProduct.piScalarRight R R (F.obj Y) (Fin n)
      change ey (TensorProduct.map l LinearMap.id z) j = l (ex z j)
      induction z using TensorProduct.induction_on with
      | zero => simp [ex, ey]
      | tmul x y => simp [ex, ey, l]
      | add z w hz hw => simp only [map_add, Pi.add_apply, hz, hw])

end Tensors

end MO84468

open MO84468
open scoped CategoryTheory.AddMonObj

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_84468.main := by
  classical
  intro k L _ _ _ S R U A hproper hgeom hcomm F e t hinj P
  obtain ⟨n, s, g, hsg⟩ := fractionalSplit P
  obtain ⟨X, hp, hg, ⟨hX⟩⟩ := powerGeometry A.X n
  let eT : F ⋙ forget (ModuleCat R) ≅ yoneda.obj A.X :=
    Functor.isoWhiskerRight e (forget AddGrpCat)
  let hX' := hX.ofIso ((powerIso n eT).symm ≪≫ (tenFreeIso F n).symm)
  obtain ⟨B, ⟨hB⟩, i, p, hip⟩ :=
    representableRetract hX' (tenMap F s) (tenMap F g) (tenSplit F s g hsg)
  obtain ⟨hpB, hgB⟩ := geometryRetract i p hip
  let G := F ⋙ MonoidalCategory.tensorRight (ModuleCat.of R ↥(P : Submodule R L)) ⋙ U
  change (G ⋙ forget AddGrpCat).RepresentableBy B at hB
  let : AddGrpObj B := AddGrpObj.ofRepresentableBy B G hB
  let isoB : yonedaAddGrpObj B ≅ G := yonedaAddGrpObjIsoOfRepresentableBy B G hB
  refine ⟨⟨B⟩, hpB, hgB, ?_, ⟨isoB.symm⟩⟩
  apply (isCommAddMonObj_iff_isAddCommutative B).mpr
  intro T
  refine ⟨⟨fun f g => ?_⟩⟩
  apply hB.homEquiv.injective
  change (isoB.hom.app (Opposite.op T)).hom (f + g) =
    (isoB.hom.app (Opposite.op T)).hom (g + f)
  let a := (isoB.hom.app (Opposite.op T)).hom
  exact (a.map_add f g).trans ((@add_comm ↥((F ⋙ MonoidalCategory.tensorRight
    (ModuleCat.of R ↥(P : Submodule R L))).obj (Opposite.op T)) _ (a f) (a g)).trans
      (a.map_add g f).symm)
