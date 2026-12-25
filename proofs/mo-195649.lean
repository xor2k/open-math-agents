import OMAStatements.S_mo_195649
import Mathlib

open OMA.S_mo_195649
open CategoryTheory
open scoped TensorProduct

namespace OMA195649

universe u v

-- Forward functor: `ModuleCat (MonoidAlgebra R G) ⥤ (SingleObj G ⥤ ModuleCat R)`
noncomputable def toFunctor (R : Type v) (G : Type u) [CommRing R] [Group G] :
    ModuleCat.{max u v} (MonoidAlgebra R G) ⥤ (SingleObj G ⥤ ModuleCat.{max u v} R) where
  obj M :=
    { obj := fun _ =>
        letI : Module R M := Module.compHom M (algebraMap R (MonoidAlgebra R G))
        ModuleCat.of R M
      map := fun { _ _ } g =>
        letI : Module R M := Module.compHom M (algebraMap R (MonoidAlgebra R G))
        ModuleCat.ofHom
          { toFun := fun m => (MonoidAlgebra.of R G g) • m
            map_add' := fun a b => smul_add _ a b
            map_smul' := fun r m => by
              change (MonoidAlgebra.of R G g) • (algebraMap R (MonoidAlgebra R G) r • m) =
                algebraMap R (MonoidAlgebra R G) r • ((MonoidAlgebra.of R G g) • m)
              rw [smul_smul, smul_smul, Algebra.commutes] }
      map_id := fun _ => by
        letI : Module R M := Module.compHom M (algebraMap R (MonoidAlgebra R G))
        ext m; change (MonoidAlgebra.of R G (1 : G)) • m = m
        rw [map_one, one_smul]
      map_comp := fun { _ _ _ } g h => by
        letI : Module R M := Module.compHom M (algebraMap R (MonoidAlgebra R G))
        ext m
        change (MonoidAlgebra.of R G (h * g)) • m =
          (MonoidAlgebra.of R G h) • ((MonoidAlgebra.of R G g) • m)
        rw [map_mul, mul_smul] }
  map := fun { M N } f =>
    { app := fun _ =>
        letI : Module R M := Module.compHom M (algebraMap R (MonoidAlgebra R G))
        letI : Module R N := Module.compHom N (algebraMap R (MonoidAlgebra R G))
        ModuleCat.ofHom
          { toFun := fun m => f.hom m
            map_add' := fun a b => f.hom.map_add a b
            map_smul' := fun r m => f.hom.map_smul (algebraMap R (MonoidAlgebra R G) r) m }
      naturality := fun { _ _ } g => by
        letI : Module R M := Module.compHom M (algebraMap R (MonoidAlgebra R G))
        letI : Module R N := Module.compHom N (algebraMap R (MonoidAlgebra R G))
        ext m
        exact f.hom.map_smul (MonoidAlgebra.of R G g) m }
  map_id := fun _ => by ext _ _; rfl
  map_comp := fun _ _ => by ext _ _; rfl

-- Helper: give a functor `F : SingleObj G ⥤ ModuleCat R` its `MonoidAlgebra R G`-module structure.
noncomputable def modOfFunctor (R : Type v) (G : Type u) [CommRing R] [Group G]
    (F : SingleObj G ⥤ ModuleCat.{max u v} R) : Module (MonoidAlgebra R G) (F.obj (SingleObj.star G)) :=
  let φ : G →* Module.End R (F.obj (SingleObj.star G)) :=
    { toFun := fun g => (F.map g).hom
      map_one' := by
        apply LinearMap.ext; intro m
        change (F.map (𝟙 (SingleObj.star G))).hom m = m
        rw [F.map_id]; rfl
      map_mul' := fun g h => by
        apply LinearMap.ext; intro m
        change (F.map (CategoryStruct.comp (X := SingleObj.star G) (Y := SingleObj.star G)
          (Z := SingleObj.star G) h g)).hom m = (F.map g).hom ((F.map h).hom m)
        rw [F.map_comp]; rfl }
  let ψ : MonoidAlgebra R G →ₐ[R] Module.End R (F.obj (SingleObj.star G)) :=
    MonoidAlgebra.lift R (Module.End R (F.obj (SingleObj.star G))) G φ
  Module.compHom (F.obj (SingleObj.star G)) ψ.toRingHom

-- Inverse functor: `(SingleObj G ⥤ ModuleCat R) ⥤ ModuleCat (MonoidAlgebra R G)`
noncomputable def ofFunctor (R : Type v) (G : Type u) [CommRing R] [Group G] :
    (SingleObj G ⥤ ModuleCat.{max u v} R) ⥤ ModuleCat.{max u v} (MonoidAlgebra R G) where
  obj F :=
    letI := modOfFunctor R G F
    ModuleCat.of (MonoidAlgebra R G) (F.obj (SingleObj.star G))
  map := fun { F₁ F₂ } η =>
    letI := modOfFunctor R G F₁
    letI := modOfFunctor R G F₂
    ModuleCat.ofHom
      { toFun := fun m => (η.app (SingleObj.star G)).hom m
        map_add' := fun a b => (η.app (SingleObj.star G)).hom.map_add a b
        map_smul' := fun a m => by
          induction a using MonoidAlgebra.induction_linear with
          | zero => simp
          | add x y hx hy =>
            simp only [RingHom.id_apply] at hx hy ⊢
            rw [add_smul, map_add, add_smul, hx, hy]
          | single g r =>
            change (η.app (SingleObj.star G)).hom
              ((MonoidAlgebra.lift R (Module.End R (F₁.obj (SingleObj.star G))) G _)
                (MonoidAlgebra.single g r) m) =
              (MonoidAlgebra.lift R (Module.End R (F₂.obj (SingleObj.star G))) G _)
                (MonoidAlgebra.single g r) ((η.app (SingleObj.star G)).hom m)
            simp only [MonoidAlgebra.lift_single, LinearMap.smul_apply, map_smul]
            congr 1
            have hnat := η.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g
            have := congrArg (fun k => k.hom m) hnat
            exact this }
  map_id := fun _ => by ext _; rfl
  map_comp := fun _ _ => by ext _; rfl

lemma equiv_moduleCat (R : Type v) (G : Type u) [CommRing R] [Group G] :
    Nonempty (ModuleCat.{max u v} (MonoidAlgebra R G) ≌ (SingleObj G ⥤ ModuleCat.{max u v} R)) := by
  let F := toFunctor R G
  let H := ofFunctor R G
  refine ⟨CategoryTheory.Equivalence.mk F H ?_ ?_⟩
  · -- Unit: `𝟙 ≅ F ⋙ H`
    let uIso : ∀ M : ModuleCat.{max u v} (MonoidAlgebra R G),
        M ≅ H.obj (F.obj M) := fun M =>
      have hsmul_eq : ∀ (a : MonoidAlgebra R G) (m : M),
          (modOfFunctor R G (F.obj M)).smul a m = a • m := by
        intro a m
        let modM := modOfFunctor R G (F.obj M)
        induction a using MonoidAlgebra.induction_linear with
        | zero =>
          have h := modM.add_smul 0 0 m
          rw [add_zero] at h
          have h0 : modM.smul 0 m = 0 :=
            add_left_cancel (a := modM.smul 0 m) (h.symm.trans (add_zero _).symm)
          exact h0.trans (zero_smul (MonoidAlgebra R G) m).symm
        | add x y hx hy =>
          exact (modM.add_smul x y m).trans ((congrArg₂ (· + ·) hx hy).trans (add_smul x y m).symm)
        | single g r =>
          have hdef : modM.smul (MonoidAlgebra.single g r) m =
              (algebraMap R (MonoidAlgebra R G) r) • ((MonoidAlgebra.of R G g) • m) := by
            let ψ := MonoidAlgebra.lift R (Module.End R ((F.obj M).obj (SingleObj.star G))) G
              { toFun := fun g => ((F.obj M).map g).hom
                map_one' := by
                  apply LinearMap.ext; intro x
                  change ((F.obj M).map (𝟙 (SingleObj.star G))).hom x = x
                  rw [(F.obj M).map_id]; rfl
                map_mul' := fun g₁ g₂ => by
                  apply LinearMap.ext; intro x
                  change ((F.obj M).map (CategoryStruct.comp (X := SingleObj.star G)
                    (Y := SingleObj.star G) (Z := SingleObj.star G) g₂ g₁)).hom x =
                    ((F.obj M).map g₁).hom (((F.obj M).map g₂).hom x)
                  rw [(F.obj M).map_comp]; rfl }
            change ψ (MonoidAlgebra.single g r) m =
              (algebraMap R (MonoidAlgebra R G) r) • ((MonoidAlgebra.of R G g) • m)
            simp only [ψ, MonoidAlgebra.lift_single, LinearMap.smul_apply]
            rfl
          rw [hdef, smul_smul, show algebraMap R (MonoidAlgebra R G) r * MonoidAlgebra.of R G g =
            MonoidAlgebra.single g r by
            simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]]
      letI : Module (MonoidAlgebra R G) ((H.obj (F.obj M)) : Type (max u v)) :=
        modOfFunctor R G (F.obj M)
      ({ toFun := fun m => m
         invFun := fun m => m
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         map_add' := fun _ _ => rfl
         map_smul' := fun a m => (hsmul_eq a m).symm } :
        M ≃ₗ[MonoidAlgebra R G] H.obj (F.obj M)).toModuleIso
    exact NatIso.ofComponents uIso (fun _ => by ext m; rfl)
  · -- Counit: `H ⋙ F ≅ 𝟙`
    let cIso : ∀ K : SingleObj G ⥤ ModuleCat.{max u v} R,
        F.obj (H.obj K) ≅ K := fun K =>
      NatIso.ofComponents
        (fun x => by
          cases x
          let e : ((F.obj (H.obj K)).obj (SingleObj.star G)) ≃ₗ[R] K.obj (SingleObj.star G) :=
            { toFun := fun m => m
              invFun := fun m => m
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun r m => by
                dsimp only [F, H, toFunctor, ofFunctor, RingHom.id_apply]
                let ψ := MonoidAlgebra.lift R (Module.End R (K.obj (SingleObj.star G))) G
                  { toFun := fun g => (K.map g).hom
                    map_one' := by
                      apply LinearMap.ext; intro x
                      change (K.map (𝟙 (SingleObj.star G))).hom x = x
                      rw [K.map_id]; rfl
                    map_mul' := fun g₁ g₂ => by
                      apply LinearMap.ext; intro x
                      change (K.map (CategoryStruct.comp (X := SingleObj.star G)
                        (Y := SingleObj.star G) (Z := SingleObj.star G) g₂ g₁)).hom x =
                        (K.map g₁).hom ((K.map g₂).hom x)
                      rw [K.map_comp]; rfl }
                exact (congrArg (fun f : Module.End R (K.obj (SingleObj.star G)) => f m)
                  (AlgHom.commutes ψ r)).trans (by rfl) }
          exact e.toModuleIso)
        (fun {x y} g => by
          cases x; cases y
          ext m
          change (MonoidAlgebra.lift R (Module.End R (K.obj (SingleObj.star G))) G _)
            (MonoidAlgebra.of R G g) m = (K.map g).hom m
          rw [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul]
          rfl)
    exact NatIso.ofComponents cIso (fun _ => by ext x m; cases x; rfl)

lemma equiv_addCommGrp (G : Type u) [Group G] :
    Nonempty (ModuleCat.{u} (MonoidAlgebra ℤ G) ≌ (SingleObj G ⥤ AddCommGrpCat.{u})) := by
  obtain ⟨e₁⟩ := equiv_moduleCat ℤ G
  let F : ModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} :=
    { obj := fun M => AddCommGrpCat.of M
      map := fun f => AddCommGrpCat.ofHom f.hom.toAddMonoidHom
      map_id := fun _ => by ext _; rfl
      map_comp := fun _ _ => by ext _; rfl }
  let H : AddCommGrpCat.{u} ⥤ ModuleCat.{u} ℤ :=
    { obj := fun A => ModuleCat.of ℤ A
      map := fun f => ModuleCat.ofHom f.hom.toIntLinearMap
      map_id := fun _ => by ext _; rfl
      map_comp := fun _ _ => by ext _; rfl }
  let eModZ : ModuleCat.{u} ℤ ≌ AddCommGrpCat.{u} :=
    CategoryTheory.Equivalence.mk F H
      (NatIso.ofComponents (fun M =>
        ({ toFun := fun m => m
           invFun := fun m => m
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := fun z m => by
             rw [RingHom.id_apply]
             let m' : (F ⋙ H).obj M := m
             let modL : Module ℤ M := M.isModule
             let modR : Module ℤ ((F ⋙ H).obj M) := ((F ⋙ H).obj M).isModule
             change modL.smul z m = modR.smul z m'
             have h0L : modL.smul 0 m = 0 :=
               add_left_cancel (a := modL.smul 0 m)
                 (by have h := modL.add_smul 0 0 m; rw [add_zero] at h; exact h.symm.trans (add_zero _).symm)
             have h0R : modR.smul 0 m' = 0 :=
               add_left_cancel (a := modR.smul 0 m')
                 (by have h := modR.add_smul 0 0 m'; rw [add_zero] at h; exact h.symm.trans (add_zero _).symm)
             have h1L : modL.smul 1 m = m := modL.one_smul m
             have h1R : modR.smul 1 m' = m' := modR.one_smul m'
             have hnegL : ∀ k : ℤ, modL.smul (-k) m = -modL.smul k m := fun k =>
               eq_neg_of_add_eq_zero_left
                 ((modL.add_smul (-k) k m).symm.trans
                   ((congrArg (fun t => modL.smul t m) (neg_add_cancel k)).trans h0L))
             have hnegR : ∀ k : ℤ, modR.smul (-k) m' = -modR.smul k m' := fun k =>
               eq_neg_of_add_eq_zero_left
                 ((modR.add_smul (-k) k m').symm.trans
                   ((congrArg (fun t => modR.smul t m') (neg_add_cancel k)).trans h0R))
             induction z using Int.induction_on with
             | zero => exact h0L.trans h0R.symm
             | succ n ih =>
               exact (modL.add_smul (n : ℤ) 1 m).trans
                 ((congrArg₂ (· + ·) ih (h1L.trans h1R.symm)).trans (modR.add_smul (n : ℤ) 1 m').symm)
             | pred n ih =>
               have hL := modL.add_smul (-(n : ℤ)) (-1) m
               have hR := modR.add_smul (-(n : ℤ)) (-1) m'
               rw [← sub_eq_add_neg] at hL hR
               exact hL.trans ((congrArg₂ (· + ·) ih
                 ((hnegL 1).trans ((congrArg Neg.neg (h1L.trans h1R.symm)).trans (hnegR 1).symm))).trans hR.symm) } :
          M ≃ₗ[ℤ] (F ⋙ H).obj M).toModuleIso)
        (fun _ => by ext _; rfl))
      (NatIso.ofComponents (fun A => (AddEquiv.refl A).toAddCommGrpIso)
        (fun _ => by ext _; rfl))
  let e₂ : (SingleObj G ⥤ ModuleCat.{u} ℤ) ≌ (SingleObj G ⥤ AddCommGrpCat.{u}) :=
    Equivalence.congrRight eModZ
  exact ⟨e₁.trans e₂⟩

lemma part3 (R G M N : Type u) [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module (MonoidAlgebra R G) N] :
    letI : Module R N := Module.compHom N (algebraMap R (MonoidAlgebra R G))
    ∃ e : (TensorProduct R (MonoidAlgebra R G) M →ₗ[MonoidAlgebra R G] N) ≃ (M →ₗ[R] N),
      ∀ f m, e f m = f (TensorProduct.tmul R (1 : MonoidAlgebra R G) m) := by
  letI : Module R N := Module.compHom N (algebraMap R (MonoidAlgebra R G))
  haveI : IsScalarTower R (MonoidAlgebra R G) N :=
    ⟨fun r a n => by
      rw [Algebra.smul_def]
      exact mul_smul (algebraMap R (MonoidAlgebra R G) r) a n⟩
  let toF : (TensorProduct R (MonoidAlgebra R G) M →ₗ[MonoidAlgebra R G] N) → (M →ₗ[R] N) :=
    fun f =>
      { toFun := fun m => f (1 ⊗ₜ[R] m)
        map_add' := fun a b => by rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun r m => by
          rw [TensorProduct.tmul_smul]
          change f (r • (1 ⊗ₜ[R] m)) = r • f (1 ⊗ₜ[R] m)
          rw [show r • (1 ⊗ₜ[R] m : TensorProduct R (MonoidAlgebra R G) M) =
            algebraMap R (MonoidAlgebra R G) r • (1 ⊗ₜ[R] m) by
              rw [TensorProduct.smul_tmul', Algebra.smul_def]; rfl,
            f.map_smul]
          rfl }
  let invF : (M →ₗ[R] N) → (TensorProduct R (MonoidAlgebra R G) M →ₗ[MonoidAlgebra R G] N) :=
    fun g =>
      let liftG : TensorProduct R (MonoidAlgebra R G) M →ₗ[R] N :=
        TensorProduct.lift
          { toFun := fun a =>
              ({ toFun := fun m => a • g m
                 map_add' := fun m₁ m₂ => by rw [map_add, smul_add]
                 map_smul' := fun r m => by
                   rw [map_smul]
                   change a • (algebraMap R (MonoidAlgebra R G) r • g m) =
                     algebraMap R (MonoidAlgebra R G) r • (a • g m)
                   rw [smul_smul, smul_smul, Algebra.commutes] } : M →ₗ[R] N)
            map_add' := fun a b => by apply LinearMap.ext; intro m; exact add_smul a b (g m)
            map_smul' := fun r a => by
              apply LinearMap.ext; intro m
              change (r • a) • g m = r • (a • g m)
              rw [Algebra.smul_def]
              exact mul_smul _ _ _ }
      { toFun := liftG
        map_add' := fun x y => liftG.map_add x y
        map_smul' := fun a x => by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul b m =>
            change (a * b) • g m = a • (b • g m)
            exact mul_smul a b (g m)
          | add x y hx hy =>
            rw [RingHom.id_apply] at hx hy ⊢
            rw [smul_add, map_add, map_add, smul_add, hx, hy] }
  refine ⟨{ toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_ }, fun _ _ => rfl⟩
  · intro f
    apply LinearMap.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      change a • f (1 ⊗ₜ[R] m) = f (a ⊗ₜ[R] m)
      rw [← f.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · intro g
    apply LinearMap.ext; intro m
    change (1 : MonoidAlgebra R G) • g m = g m
    exact one_smul _ _

lemma part4 (G E M : Type u) [Group G] [AddCommGroup M] [DistribMulAction G M]
    [MulAction G E] (e₀ : E) (htors : ∀ e : E, ∃! g : G, g • e₀ = e) :
    Nonempty (EquivariantMaps G E M ≃+ M) := by
  let e : EquivariantMaps G E M ≃+ M :=
    { toFun := fun f => f.1 e₀
      invFun := fun m => ⟨fun x => (htors x).choose • m, fun g x => by
        dsimp only
        have huniq : (htors (g • x)).choose = g * (htors x).choose :=
          (htors (g • x)).unique (htors (g • x)).choose_spec.1 (by
            rw [mul_smul, (htors x).choose_spec.1])
        rw [huniq, mul_smul]⟩
      left_inv := fun f => Subtype.ext (funext fun x => by
        change (htors x).choose • f.1 e₀ = f.1 x
        rw [← f.2, (htors x).choose_spec.1])
      right_inv := fun m => by
        have h1 : (htors e₀).choose = 1 :=
          (htors e₀).unique (htors e₀).choose_spec.1 (one_smul G e₀)
        change (htors e₀).choose • m = m
        rw [h1, one_smul]
      map_add' := fun _ _ => rfl }
  exact ⟨e⟩

end OMA195649

theorem OMA.solution : type_of% @OMA.S_mo_195649.main :=
  ⟨OMA195649.equiv_moduleCat, OMA195649.equiv_addCommGrp, OMA195649.part3, OMA195649.part4⟩
