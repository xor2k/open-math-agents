import OMAStatements.S_mo_385497
import Mathlib

open CategoryTheory

namespace OMA.P_mo_385497

open OMA.S_mo_385497

/-! ### Section 1: Promonad ↔ Identity-on-Objects Functor Equivalence -/

lemma promonadOfIOO_klIOO {C : Type} [SmallCategory C] (P : Promonad C) :
    promonadOfIOO (klIOO P) = P := by
  cases P with
  | mk P lmap rmap lmap_id rmap_id lmap_comp rmap_comp lmap_rmap unit mul
      unit_lmap unit_rmap mul_dinat mul_lmap mul_rmap mul_assoc unit_mul mul_unit =>
    have hl : ∀ {a b c : C} (f : a ⟶ b) (x : P b c), mul (unit f) x = lmap f x := by
      intro a b c f x
      calc mul (unit f) x
          = mul (unit (f ≫ 𝟙 b)) x := by rw [Category.comp_id]
        _ = mul (lmap f (unit (𝟙 b))) x := by rw [unit_lmap]
        _ = lmap f (mul (unit (𝟙 b)) x) := by rw [mul_lmap]
        _ = lmap f x := by rw [unit_mul]
    have hr : ∀ {a b c : C} (x : P a b) (g : b ⟶ c), mul x (unit g) = rmap x g := by
      intro a b c x g
      calc mul x (unit g)
          = mul x (unit (𝟙 b ≫ g)) := by rw [Category.id_comp]
        _ = mul x (rmap (unit (𝟙 b)) g) := by rw [unit_rmap]
        _ = rmap (mul x (unit (𝟙 b))) g := by rw [mul_rmap]
        _ = rmap x g := by rw [mul_unit]
    dsimp only [promonadOfIOO, klIOO, klFunctor, klCategory]
    congr 1
    · funext a b c f x; exact hl f x
    · funext a b c x g; exact hr x g

lemma klIOO_eqToHom {C : Type} [SmallCategory C] (J : IOOFunctor C)
    {a b : C} (hab : a = b) :
    (eqToHom (congrArg KlObj.mk hab) : (⟨a⟩ : KlObj (promonadOfIOO J)) ⟶ ⟨b⟩) =
      eqToHom (congrArg J.F.obj hab) := by
  subst hab
  change J.F.map (𝟙 a) = 𝟙 (J.F.obj a)
  exact J.F.map_id a

lemma functor_eq_of_obj_eq {C D : Type} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (hobj : F.obj = G.obj)
    (hmap : ∀ {X Y : C} (f : X ⟶ Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G
  dsimp at hobj
  subst hobj
  congr
  funext X Y f
  exact eq_of_heq (hmap f)

lemma ioo_kl_iso {C : Type} [SmallCategory C] (J : IOOFunctor C) :
    ∃ (Φ : KlObj (promonadOfIOO J) ⥤ J.B) (Ψ : J.B ⥤ KlObj (promonadOfIOO J)),
      Φ ⋙ Ψ = 𝟭 (KlObj (promonadOfIOO J)) ∧
      Ψ ⋙ Φ = 𝟭 J.B ∧
      klFunctor (promonadOfIOO J) ⋙ Φ = J.F := by
  let Φ : KlObj (promonadOfIOO J) ⥤ J.B :=
    { obj := fun x => J.F.obj x.obj
      map := fun f => f
      map_id := fun x => J.F.map_id x.obj
      map_comp := fun _ _ => rfl }
  have hobj_inv : ∀ y : J.B, J.F.obj (J.objEquiv.symm y) = y := fun y => by
    rw [J.obj_eq, J.objEquiv.apply_symm_apply]
  have hobj_c : ∀ a : C, J.objEquiv.symm (J.F.obj a) = a := fun a => by
    rw [J.obj_eq, J.objEquiv.symm_apply_apply]
  let Ψ : J.B ⥤ KlObj (promonadOfIOO J) :=
    { obj := fun y => ⟨J.objEquiv.symm y⟩
      map := fun {y₁ y₂} g =>
        (eqToHom (hobj_inv y₁) ≫ g ≫ eqToHom (hobj_inv y₂).symm :
          J.F.obj (J.objEquiv.symm y₁) ⟶ J.F.obj (J.objEquiv.symm y₂))
      map_id := fun y => by
        change eqToHom (hobj_inv y) ≫ 𝟙 y ≫ eqToHom (hobj_inv y).symm =
          J.F.map (𝟙 (J.objEquiv.symm y))
        rw [Category.id_comp, eqToHom_trans, eqToHom_refl, J.F.map_id]
      map_comp := fun {y₁ y₂ y₃} g₁ g₂ => by
        change eqToHom (hobj_inv y₁) ≫ (g₁ ≫ g₂) ≫ eqToHom (hobj_inv y₃).symm =
          (eqToHom (hobj_inv y₁) ≫ g₁ ≫ eqToHom (hobj_inv y₂).symm) ≫
            (eqToHom (hobj_inv y₂) ≫ g₂ ≫ eqToHom (hobj_inv y₃).symm)
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  refine ⟨Φ, Ψ, ?_, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun x => congrArg KlObj.mk (hobj_c x.obj)) (fun x y f => ?_)
    have hx : (eqToHom (congrArg KlObj.mk (hobj_c x.obj)) :
        (⟨J.objEquiv.symm (J.F.obj x.obj)⟩ : KlObj (promonadOfIOO J)) ⟶ x) =
        eqToHom (hobj_inv (J.F.obj x.obj)) := klIOO_eqToHom J (hobj_c x.obj)
    have hy : (eqToHom (congrArg KlObj.mk (hobj_c y.obj)).symm :
        y ⟶ (⟨J.objEquiv.symm (J.F.obj y.obj)⟩ : KlObj (promonadOfIOO J))) =
        eqToHom (hobj_inv (J.F.obj y.obj)).symm := klIOO_eqToHom J (hobj_c y.obj).symm
    change eqToHom (hobj_inv (J.F.obj x.obj)) ≫ f ≫ eqToHom (hobj_inv (J.F.obj y.obj)).symm =
      (eqToHom (congrArg KlObj.mk (hobj_c x.obj)) :
        (⟨J.objEquiv.symm (J.F.obj x.obj)⟩ : KlObj (promonadOfIOO J)) ⟶ x) ≫
      f ≫
      (eqToHom (congrArg KlObj.mk (hobj_c y.obj)).symm :
        y ⟶ (⟨J.objEquiv.symm (J.F.obj y.obj)⟩ : KlObj (promonadOfIOO J)))
    rw [hx, hy]
    rfl
  · refine CategoryTheory.Functor.ext (fun y => hobj_inv y) (fun y₁ y₂ g => rfl)
  · exact functor_eq_of_obj_eq rfl (fun _ => HEq.rfl)

/-! ### Section 2: Self-Duality of Promonads -/

lemma promonad_self_duality {C : Type} [SmallCategory C] (P : Promonad C) :
    ∃ (Φ : KlObj P.op ⥤ (KlObj P)ᵒᵖ) (Ψ : (KlObj P)ᵒᵖ ⥤ KlObj P.op),
      Φ ⋙ Ψ = 𝟭 (KlObj P.op) ∧
      Ψ ⋙ Φ = 𝟭 (KlObj P)ᵒᵖ := by
  let Φ : KlObj P.op ⥤ (KlObj P)ᵒᵖ :=
    { obj := fun x => Opposite.op ⟨x.obj.unop⟩
      map := fun f => Quiver.Hom.op f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let Ψ : (KlObj P)ᵒᵖ ⥤ KlObj P.op :=
    { obj := fun y => ⟨Opposite.op y.unop.obj⟩
      map := fun g => g.unop
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨Φ, Ψ, ?_, ?_⟩
  · exact functor_eq_of_obj_eq rfl (fun _ => HEq.rfl)
  · exact functor_eq_of_obj_eq rfl (fun _ => HEq.rfl)

/-! ### Section 3: Full Faithfulness of Kleisli ↪ Eilenberg–Moore -/

lemma kleisliToEM_bijective {C : Type} [SmallCategory C] (T : Monad C)
    (x y : KlObj (promonadOfMonad T)) :
    Function.Bijective (fun f : x ⟶ y => (kleisliToEM T).map f) := by
  constructor
  · intro f₁ f₂ hEq
    let f₁' : x.obj ⟶ T.obj y.obj := f₁
    let f₂' : x.obj ⟶ T.obj y.obj := f₂
    have hf : T.map f₁' ≫ T.μ.app y.obj = T.map f₂' ≫ T.μ.app y.obj := congrArg EMHom.f hEq
    have h1 : ∀ f : x.obj ⟶ T.obj y.obj, T.η.app x.obj ≫ (T.map f ≫ T.μ.app y.obj) = f := by
      intro f
      rw [← Category.assoc, ← T.η.naturality f, Category.assoc, T.left_unit, Category.comp_id]
      rfl
    change f₁' = f₂'
    rw [← h1 f₁', hf, h1 f₂']
  · intro g
    let gf : T.obj x.obj ⟶ T.obj y.obj := g.f
    have gh : T.μ.app x.obj ≫ gf = T.map gf ≫ T.μ.app y.obj := g.h
    let f : x.obj ⟶ T.obj y.obj := T.η.app x.obj ≫ gf
    refine ⟨f, ?_⟩
    have h : T.map (T.η.app x.obj ≫ gf) ≫ T.μ.app y.obj = gf := by
      rw [T.map_comp, Category.assoc, ← gh, ← Category.assoc, T.right_unit, Category.id_comp]
    have hmk : ∀ {a b : (freeEMAlg T x.obj).A ⟶ (freeEMAlg T y.obj).A} {ha hb},
        a = b → (EMHom.mk a ha : EMHom (freeEMAlg T x.obj) (freeEMAlg T y.obj)) = EMHom.mk b hb := by
      rintro a _ ha hb rfl; rfl
    exact hmk h

/-! ### Section 4: Structure-Semantics Bracketing for Any Adjunction $F \dashv U$ -/

lemma structure_semantics_bracketing (C D : Type) [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (U : D ⥤ C) (adj : F ⊣ U) :
    ∃ (L : KlObj (promonadOfMonad adj.toMonad) ⥤ D)
      (R : D ⥤ EMAlg adj.toMonad),
      klFunctor (promonadOfMonad adj.toMonad) ⋙ L = F ∧
      R ⋙ emForget adj.toMonad = U ∧
      L ⋙ R = kleisliToEM adj.toMonad ∧
      (∀ (L' : KlObj (promonadOfMonad adj.toMonad) ⥤ D)
         (hobj : ∀ a : C, L'.obj ⟨a⟩ = F.obj a),
         (∀ {a b : C} (f : a ⟶ U.obj (F.obj b)),
           adj.unit.app a ≫ U.map (eqToHom (hobj a).symm ≫
             L'.map (X := (⟨a⟩ : KlObj (promonadOfMonad adj.toMonad)))
                    (Y := (⟨b⟩ : KlObj (promonadOfMonad adj.toMonad))) f ≫
             eqToHom (hobj b)) = f) →
         L' = L) := by
  let L : KlObj (promonadOfMonad adj.toMonad) ⥤ D :=
    { obj := fun x => F.obj x.obj
      map := fun {x y} f =>
        let f' : x.obj ⟶ U.obj (F.obj y.obj) := f
        F.map f' ≫ adj.counit.app (F.obj y.obj)
      map_id := fun x => by
        change F.map (𝟙 x.obj ≫ adj.unit.app x.obj) ≫ adj.counit.app (F.obj x.obj) = 𝟙 (F.obj x.obj)
        rw [Category.id_comp, adj.left_triangle_components]
      map_comp := fun {x y z} f g => by
        let f' : x.obj ⟶ U.obj (F.obj y.obj) := f
        let g' : y.obj ⟶ U.obj (F.obj z.obj) := g
        change F.map (f' ≫ U.map (F.map g') ≫ U.map (adj.counit.app (F.obj z.obj))) ≫
            adj.counit.app (F.obj z.obj) =
          (F.map f' ≫ adj.counit.app (F.obj y.obj)) ≫ (F.map g' ≫ adj.counit.app (F.obj z.obj))
        simp only [F.map_comp, Category.assoc]
        congr 1
        have hnat1 : F.map (U.map (adj.counit.app (F.obj z.obj))) ≫ adj.counit.app (F.obj z.obj) =
            adj.counit.app (F.obj (U.obj (F.obj z.obj))) ≫ adj.counit.app (F.obj z.obj) :=
          adj.counit.naturality (adj.counit.app (F.obj z.obj))
        have hnat2 : F.map (U.map (F.map g')) ≫ adj.counit.app (F.obj (U.obj (F.obj z.obj))) =
            adj.counit.app (F.obj y.obj) ≫ F.map g' :=
          adj.counit.naturality (F.map g')
        rw [hnat1, ← Category.assoc, hnat2, Category.assoc] }
  let R : D ⥤ EMAlg adj.toMonad :=
    { obj := fun d =>
        { A := U.obj d
          a := U.map (adj.counit.app d)
          unit := adj.right_triangle_components d
          assoc := by
            change U.map (adj.counit.app (F.obj (U.obj d))) ≫ U.map (adj.counit.app d) =
              U.map (F.map (U.map (adj.counit.app d))) ≫ U.map (adj.counit.app d)
            have hnat : F.map (U.map (adj.counit.app d)) ≫ adj.counit.app d =
                adj.counit.app (F.obj (U.obj d)) ≫ adj.counit.app d :=
              adj.counit.naturality (adj.counit.app d)
            rw [← U.map_comp, ← U.map_comp, hnat] }
      map := fun {d₁ d₂} g =>
        { f := U.map g
          h := by
            change U.map (adj.counit.app d₁) ≫ U.map g =
              U.map (F.map (U.map g)) ≫ U.map (adj.counit.app d₂)
            have hnat : F.map (U.map g) ≫ adj.counit.app d₂ = adj.counit.app d₁ ≫ g :=
              adj.counit.naturality g
            rw [← U.map_comp, ← U.map_comp, hnat] }
      map_id := fun d => by
        have hmk : ∀ {X : EMAlg adj.toMonad} {a b : X.A ⟶ X.A} {ha hb},
            a = b → (EMHom.mk a ha : EMHom X X) = EMHom.mk b hb := by
          rintro _ a _ ha hb rfl; rfl
        exact hmk (U.map_id d)
      map_comp := fun {d₁ d₂ d₃} g₁ g₂ => by
        have hmk : ∀ {X Y : EMAlg adj.toMonad} {a b : X.A ⟶ Y.A} {ha hb},
            a = b → (EMHom.mk a ha : EMHom X Y) = EMHom.mk b hb := by
          rintro _ _ a _ ha hb rfl; rfl
        exact hmk (U.map_comp g₁ g₂) }
  refine ⟨L, R, ?_, ?_, ?_, ?_⟩
  · refine functor_eq_of_obj_eq rfl (fun {a b} g => heq_of_eq ?_)
    change F.map (g ≫ adj.unit.app b) ≫ adj.counit.app (F.obj b) = F.map g
    rw [F.map_comp, Category.assoc, adj.left_triangle_components, Category.comp_id]
  · exact functor_eq_of_obj_eq rfl (fun _ => HEq.rfl)
  · refine functor_eq_of_obj_eq rfl (fun {x y} f => heq_of_eq ?_)
    let f' : x.obj ⟶ U.obj (F.obj y.obj) := f
    have hmk : ∀ {a b : (freeEMAlg adj.toMonad x.obj).A ⟶ (freeEMAlg adj.toMonad y.obj).A} {ha hb},
        a = b → (EMHom.mk a ha : EMHom (freeEMAlg adj.toMonad x.obj) (freeEMAlg adj.toMonad y.obj)) = EMHom.mk b hb := by
      rintro a _ ha hb rfl; rfl
    exact hmk (U.map_comp (F.map f') (adj.counit.app (F.obj y.obj)))
  · intro L' hobj huniq
    refine CategoryTheory.Functor.ext (fun x => by cases x with | mk a => exact hobj a) (fun x y f => ?_)
    cases x with
    | mk a =>
      cases y with
      | mk b =>
        let f' : a ⟶ U.obj (F.obj b) := f
        have h1 := huniq f'
        have hnat : adj.unit.app a ≫ U.map (F.map f') = f' ≫ adj.unit.app (U.obj (F.obj b)) :=
          (adj.unit.naturality f').symm
        have h2 : adj.unit.app a ≫ U.map (F.map f' ≫ adj.counit.app (F.obj b)) = f' := by
          rw [U.map_comp, ← Category.assoc, hnat, Category.assoc,
            adj.right_triangle_components, Category.comp_id]
        have hEq : adj.homEquiv a (F.obj b) (eqToHom (hobj a).symm ≫
            L'.map (X := (⟨a⟩ : KlObj (promonadOfMonad adj.toMonad)))
                   (Y := (⟨b⟩ : KlObj (promonadOfMonad adj.toMonad))) f' ≫
            eqToHom (hobj b)) =
            adj.homEquiv a (F.obj b) (F.map f' ≫ adj.counit.app (F.obj b)) := by
          simp only [Adjunction.homEquiv_unit]
          rw [h1, h2]
        have hinj := (adj.homEquiv a (F.obj b)).injective hEq
        -- Convert `eqToHom (hobj a).symm ≫ L'.map f ≫ eqToHom (hobj b) = L.map f`
        -- to `L'.map f = eqToHom (hobj a) ≫ L.map f ≫ eqToHom (hobj b).symm`
        calc L'.map f
            = eqToHom (hobj a) ≫ (eqToHom (hobj a).symm ≫ L'.map f ≫ eqToHom (hobj b)) ≫
                eqToHom (hobj b).symm := by
              simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
                eqToHom_trans_assoc, Category.id_comp]
          _ = eqToHom (hobj a) ≫ L.map f ≫ eqToHom (hobj b).symm := by rw [hinj]

/-! ### Final Assembly -/

theorem main_proof : type_of% @OMA.S_mo_385497.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C _ P; exact promonadOfIOO_klIOO P
  · intro C _ J; exact ioo_kl_iso J
  · intro C _ P; exact promonad_self_duality P
  · intro C _ T x y; exact kleisliToEM_bijective T x y
  · intro C D _ _ F U adj; exact structure_semantics_bracketing C D F U adj

end OMA.P_mo_385497

theorem OMA.solution : type_of% @OMA.S_mo_385497.main :=
  OMA.P_mo_385497.main_proof
