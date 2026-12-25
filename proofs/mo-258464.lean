import OMAStatements.S_mo_258464

open OMA.S_mo_258464

namespace OMA.P258464

open CategoryTheory MonoidalCategory

section
variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] [MonoidalClosed C] {G : Type} [Group G]

/-- `m` is compatible with `a` on `X` and `b` on `Y` -/
def E {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') (m : (ihom X).obj Y ⟶ (ihom X').obj Y') : Prop :=
  (a ⊗ₘ m) ≫ (ihom.ev X').app Y' = (ihom.ev X).app Y ≫ b

theorem E_id (X Y : C) : E (𝟙 X) (𝟙 Y) (𝟙 ((ihom X).obj Y)) := by
  unfold E
  rw [id_tensorHom_id, Category.id_comp]
  exact (Category.comp_id _).symm

theorem E_comp {X Y X' Y' X'' Y'' : C} {a : X ⟶ X'} {b : Y ⟶ Y'} {m : (ihom X).obj Y ⟶ (ihom X').obj Y'}
    {a' : X' ⟶ X''} {b' : Y' ⟶ Y''} {m' : (ihom X').obj Y' ⟶ (ihom X'').obj Y''} (h : E a b m) (h' : E a' b' m') :
    E (a ≫ a') (b ≫ b') (m ≫ m') := by
  unfold E at *
  rw [← tensorHom_comp_tensorHom, Category.assoc, h', ← Category.assoc, h, Category.assoc]

/-- a map to `Hom (X, Y)` is determined by its composite with the evaluation, also after an isomorphism of `X` -/
theorem ev_inj {X X' Y Z : C} (a : X ≅ X') (m m' : Z ⟶ (ihom X').obj Y)
    (h : (a.hom ⊗ₘ m) ≫ (ihom.ev X').app Y = (a.hom ⊗ₘ m') ≫ (ihom.ev X').app Y) : m = m' := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc] at h
  have h2 := congrArg (fun z => (a.inv ▷ Z) ≫ z) h
  simp only [inv_hom_whiskerRight_assoc] at h2
  exact h2

theorem E_unique {X Y X' Y' : C} (a : X ≅ X') (b : Y ⟶ Y') (m m' : (ihom X).obj Y ⟶ (ihom X').obj Y')
    (h : E a.hom b m) (h' : E a.hom b m') : m = m' :=
  ev_inj a m m' (h.trans h'.symm)

/-- the conjugation action -/
noncomputable def conj {X Y : C} (a : Aut X) (b : Aut Y) : (ihom X).obj Y ⟶ (ihom X).obj Y :=
  MonoidalClosed.curry ((a.inv ▷ _) ≫ (ihom.ev X).app Y ≫ b.hom)

theorem E_conj {X Y : C} (a : Aut X) (b : Aut Y) : E a.hom b.hom (conj a b) := by
  unfold E conj
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have h : a.hom ▷ ((ihom X).obj Y) ≫ a.inv ▷ ((ihom X).obj Y) = 𝟙 _ := by
    rw [← comp_whiskerRight, a.hom_inv_id, id_whiskerRight]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ (ihom.ev X).app Y ≫ b.hom) h).trans
    (Category.id_comp _))

variable {X Y : C}

theorem conj_one : conj (1 : Aut X) (1 : Aut Y) = 𝟙 _ :=
  E_unique (1 : Aut X) _ _ _ (E_conj _ _) (E_id X Y)

theorem conj_mul (a a' : Aut X) (b b' : Aut Y) : conj (a * a') (b * b') = conj a' b' ≫ conj a b :=
  E_unique (a * a') _ _ _ (E_conj _ _) (E_comp (E_conj a' b') (E_conj a b))

noncomputable def act (ρX : G →* Aut X) (ρY : G →* Aut Y) : G →* Aut ((ihom X).obj Y) where
  toFun g :=
    { hom := conj (ρX g) (ρY g)
      inv := conj (ρX g⁻¹) (ρY g⁻¹)
      hom_inv_id := by
        rw [← conj_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, conj_one]
      inv_hom_id := by
        rw [← conj_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, conj_one] }
  map_one' := by
    apply Iso.ext
    change conj (ρX 1) (ρY 1) = 𝟙 _
    rw [map_one, map_one, conj_one]
  map_mul' g h := by
    apply Iso.ext
    change conj (ρX (g * h)) (ρY (g * h)) = conj (ρX h) (ρY h) ≫ conj (ρX g) (ρY g)
    rw [map_mul, map_mul, conj_mul]

theorem exists_unique (ρX : G →* Aut X) (ρY : G →* Aut Y) :
    ∃! ρM : G →* Aut ((ihom X).obj Y), EvEquivariant ρX ρY ρM := by
  refine ⟨act ρX ρY, fun g => E_conj _ _, fun ρ hρ => ?_⟩
  ext g : 2
  exact E_unique (ρX g) _ _ _ (hρ g) (E_conj _ _)

/-- the characterization of the map induced by `u` and `v` -/
theorem ind_char {X Y X' Y' : C} (u : X' ⟶ X) (v : Y ⟶ Y') :
    X' ◁ ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v) ≫ (ihom.ev X').app Y' =
      u ▷ _ ≫ (ihom.ev X).app Y ≫ v := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihom.ev_naturality, ← Category.assoc,
    MonoidalClosed.id_tensor_pre_app_comp_ev, Category.assoc]

theorem natural {X Y X' Y' : C} (ρX : G →* Aut X) (ρY : G →* Aut Y) (ρX' : G →* Aut X') (ρY' : G →* Aut Y')
    (ρM : G →* Aut ((ihom X).obj Y)) (ρM' : G →* Aut ((ihom X').obj Y')) (h : EvEquivariant ρX ρY ρM)
    (h' : EvEquivariant ρX' ρY' ρM') (u : X' ⟶ X) (v : Y ⟶ Y') (hu : ∀ g, (ρX' g).hom ≫ u = u ≫ (ρX g).hom)
    (hv : ∀ g, (ρY g).hom ≫ v = v ≫ (ρY' g).hom) (g : G) :
    (ρM g).hom ≫ ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v) =
      ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v) ≫ (ρM' g).hom := by
  have hi := ind_char u v
  generalize (MonoidalClosed.pre u).app Y ≫ (ihom X').map v = w at hi ⊢
  apply ev_inj (ρX' g)
  have e1 : ((ρX' g).hom ⊗ₘ ((ρM g).hom ≫ w)) ≫ (ihom.ev X').app Y' =
      (u ▷ _) ≫ ((ρX g).hom ⊗ₘ (ρM g).hom) ≫ (ihom.ev X).app Y ≫ v := by
    calc _ = ((ρX' g).hom ⊗ₘ (ρM g).hom) ≫ (X' ◁ w) ≫ (ihom.ev X').app Y' := by
          rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      _ = (((ρX' g).hom ⊗ₘ (ρM g).hom) ≫ (u ▷ _)) ≫ (ihom.ev X).app Y ≫ v := by
          rw [hi, Category.assoc]
      _ = ((u ▷ _) ≫ ((ρX g).hom ⊗ₘ (ρM g).hom)) ≫ (ihom.ev X).app Y ≫ v := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hu g,
            Category.comp_id, Category.id_comp]
      _ = _ := by rw [Category.assoc]
  have e2 : ((ρX' g).hom ⊗ₘ (w ≫ (ρM' g).hom)) ≫ (ihom.ev X').app Y' =
      (u ▷ _) ≫ (ihom.ev X).app Y ≫ v ≫ (ρY' g).hom := by
    calc _ = (X' ◁ w) ≫ ((ρX' g).hom ⊗ₘ (ρM' g).hom) ≫ (ihom.ev X').app Y' := by
          rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      _ = ((X' ◁ w) ≫ (ihom.ev X').app Y') ≫ (ρY' g).hom := by
          rw [h' g, Category.assoc]
      _ = _ := by
          rw [hi]
          simp only [Category.assoc]
  rw [e1, e2, ← hv g]
  have := h g
  rw [← Category.assoc ((ρX g).hom ⊗ₘ (ρM g).hom), this]
  simp only [Category.assoc]

/-- the representation on `H (M)` -/
noncomputable def rep {M : C} (ρM : G →* Aut M) (K : Type) [Field K] (H : Cᵒᵖ ⥤ ModuleCat.{0} K) :
    Representation K G (H.obj (Opposite.op M)) where
  toFun g := (H.map (ρM g⁻¹).hom.op).hom
  map_one' := by
    have : (ρM 1⁻¹).hom = 𝟙 M := by
      rw [inv_one, map_one]
      rfl
    rw [this, op_id, H.map_id]
    rfl
  map_mul' g h := by
    have : (ρM (g * h)⁻¹).hom = (ρM g⁻¹).hom ≫ (ρM h⁻¹).hom := by
      rw [mul_inv_rev, map_mul]
      rfl
    rw [this, op_comp, H.map_comp]
    rfl

theorem rep_natural {M M' : C} (ρM : G →* Aut M) (ρM' : G →* Aut M') (w : M ⟶ M')
    (hw : ∀ g, (ρM g).hom ≫ w = w ≫ (ρM' g).hom) (K : Type) [Field K] (H : Cᵒᵖ ⥤ ModuleCat.{0} K) (g : G)
    (x : H.obj (Opposite.op M')) : (H.map w.op).hom (rep ρM' K H g x) = rep ρM K H g ((H.map w.op).hom x) := by
  have h1 : H.map (ρM' g⁻¹).hom.op ≫ H.map w.op = H.map w.op ≫ H.map (ρM g⁻¹).hom.op := by
    rw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp, hw]
  exact congrArg (fun z => z.hom x) h1

end

theorem trace_eq (K : Type) [Field K] (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (σ : Equiv.Perm X) (τ : Equiv.Perm Y) :
    LinearMap.trace K _ (frobH0 K σ τ) = (Fintype.card {f : X → Y // ∀ x, f (σ x) = τ (f x)} : K) := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (X → Y)), Matrix.trace]
  have h : ∀ f : X → Y, (LinearMap.toMatrix (Pi.basisFun K (X → Y)) (Pi.basisFun K (X → Y)) (frobH0 K σ τ)).diag f =
      if (∀ x, f (σ x) = τ (f x)) then 1 else 0 := by
    intro f
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    unfold frobH0
    rw [LinearMap.funLeft_apply, Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [funext_iff]
    refine forall_congr' fun x => ?_
    simp only [Function.comp_apply]
    rw [Equiv.symm_apply_eq]
  rw [Finset.sum_congr rfl fun f _ => h f, Finset.sum_boole, Fintype.card_subtype]

end OMA.P258464

open OMA.P258464 in
theorem OMA.solution : type_of% @OMA.S_mo_258464.main := by
  refine ⟨?_, trace_eq, ⟨1, 1, Equiv.swap true false, 1, ?_⟩⟩
  · intro C _ _ _ G _
    refine ⟨fun X Y ρX ρY => exists_unique ρX ρY, ?_⟩
    intro X Y X' Y' ρX ρY ρX' ρY' ρM ρM' h h' u v hu hv
    have hn := natural ρX ρY ρX' ρY' ρM ρM' h h' u v hu hv
    exact ⟨hn, fun K _ H => ⟨rep ρM K H, rep ρM' K H, fun _ => rfl, fun _ => rfl,
      fun g x => rep_natural ρM ρM' _ hn K H g x⟩⟩
  · rw [trace_eq, trace_eq]
    have h1 : Nat.card {f : Bool → Bool // ∀ x, f ((1 : Equiv.Perm Bool) x) = (1 : Equiv.Perm Bool) (f x)} = 4 := by
      rw [Nat.card_eq_fintype_card]
      decide
    have h2 : Nat.card {f : Bool → Bool // ∀ x, f ((Equiv.swap true false) x) = (1 : Equiv.Perm Bool) (f x)} = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h1, h2]
    norm_num
