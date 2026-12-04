import OMAStatements.S_mo_499111
open OMA.S_mo_499111
open scoped commutatorElement
namespace MO499111

lemma commutator_eq {G : Type*} [Group G] {x y t : G}
    (h : x * y = t * (y * x)) : ⁅x, y⁆ = t := by
  calc
    ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by rw [commutatorElement_def]; group
    _ = t := by rw [h, mul_inv_cancel_right]

def generatorPair {G : Type*} (x y : G) : Fin 2 → G :=
  Fin.cases x (fun _ => y)

@[simp] lemma generatorPair_zero {G : Type*} (x y : G) : generatorPair x y 0 = x := rfl

@[simp] lemma generatorPair_one {G : Type*} (x y : G) : generatorPair x y 1 = y := rfl

def presentationMap {G : Type*} [Group G] (x y : G)
    (hx : Commute ⁅x, y⁆ x) (hy : Commute ⁅x, y⁆ y) : H →* G :=
  PresentedGroup.toGroup (f := generatorPair x y) (by
    intro r hr
    change r ∈ ({⁅⁅gx, gy⁆, gx⁆, ⁅⁅gx, gy⁆, gy⁆} : Set _) at hr
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hr :
        r = ⁅⁅gx, gy⁆, gx⁆ ∨ r = ⁅⁅gx, gy⁆, gy⁆) with h | h
    · rw [h]
      simpa only [map_commutatorElement, gx, gy, FreeGroup.lift_apply_of,
        generatorPair_zero, generatorPair_one] using
        (commutatorElement_eq_one_iff_commute.mpr hx)
    · rw [h]
      simpa only [map_commutatorElement, gx, gy, FreeGroup.lift_apply_of,
        generatorPair_zero, generatorPair_one] using
        (commutatorElement_eq_one_iff_commute.mpr hy))

lemma presentationMap_x {G : Type*} [Group G] (x y : G)
    (hx : Commute ⁅x, y⁆ x) (hy : Commute ⁅x, y⁆ y) :
    presentationMap x y hx hy (PresentedGroup.of 0) = x := by
  unfold presentationMap
  rw [PresentedGroup.toGroup.of]
  rfl

lemma presentationMap_y {G : Type*} [Group G] (x y : G)
    (hx : Commute ⁅x, y⁆ x) (hy : Commute ⁅x, y⁆ y) :
    presentationMap x y hx hy (PresentedGroup.of 1) = y := by
  unfold presentationMap
  rw [PresentedGroup.toGroup.of]
  rfl

abbrev K := RatFunc (ZMod 2)
abbrev V := ℤ → K
abbrev E := V ≃ₗ[ℤ] V

noncomputable def t : K := RatFunc.X

lemma t_ne_zero : t ≠ 0 := RatFunc.X_ne_zero

lemma t_pow_ne_one (n : ℕ) (hn : 0 < n) : t ^ n ≠ 1 := by
  intro h
  have hp : (Polynomial.X : Polynomial (ZMod 2)) ^ n = 1 := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    simpa only [map_pow, RatFunc.algebraMap_X, map_one, t] using h
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff n) hp
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Nat.ne_of_gt hn] at hc

lemma t_sub_one_ne_zero : t - 1 ≠ 0 := by
  exact sub_ne_zero.mpr (by simpa only [pow_one] using t_pow_ne_one 1 (by decide))

noncomputable def diagonal (w : ℤ → K) (hw : ∀ i, w i ≠ 0) : E :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun f i => w i * f i
      invFun := fun f i => (w i)⁻¹ * f i
      left_inv := by
        intro f
        funext i
        change (w i)⁻¹ * (w i * f i) = f i
        rw [← mul_assoc, inv_mul_cancel₀ (hw i), one_mul]
      right_inv := by
        intro f
        funext i
        change w i * ((w i)⁻¹ * f i) = f i
        rw [← mul_assoc, mul_inv_cancel₀ (hw i), one_mul]
      map_add' := by
        intro f g
        funext i
        exact mul_add _ _ _ }

noncomputable def X : E :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun f i => f (i + 1)
      invFun := fun f i => f (i - 1)
      left_inv := by
        intro f
        funext i
        change f (i - 1 + 1) = f i
        rw [sub_add_cancel]
      right_inv := by
        intro f
        funext i
        change f (i + 1 - 1) = f i
        rw [add_sub_cancel_right]
      map_add' := by intros; rfl }

noncomputable def Y : E :=
  diagonal (fun i => t ^ i * (t - 1)⁻¹)
    (fun i => mul_ne_zero (zpow_ne_zero i t_ne_zero) (inv_ne_zero t_sub_one_ne_zero))

noncomputable def T : E := diagonal (fun _ => t) (fun _ => t_ne_zero)

noncomputable def D : E :=
  diagonal (fun _ => (t - 1)⁻¹) (fun _ => inv_ne_zero t_sub_one_ne_zero)

lemma XY : X * Y = T * (Y * X) := by
  apply LinearEquiv.ext
  intro f
  funext i
  change (t ^ (i + 1) * (t - 1)⁻¹) * f (i + 1) =
    t * ((t ^ i * (t - 1)⁻¹) * f (i + 1))
  rw [zpow_add₀ t_ne_zero, zpow_one]
  ring

lemma TX : Commute T X := by
  apply LinearEquiv.ext
  intro f
  rfl

lemma TY : Commute T Y := by
  apply LinearEquiv.ext
  intro f
  funext i
  change t * ((t ^ i * (t - 1)⁻¹) * f i) =
    (t ^ i * (t - 1)⁻¹) * (t * f i)
  ring

noncomputable def C : Subgroup E := Subgroup.centralizer {D}

noncomputable def XC : C := ⟨X, by
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  apply LinearEquiv.ext
  intro f
  rfl⟩

noncomputable def YC : C := ⟨Y, by
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  apply LinearEquiv.ext
  intro f
  funext i
  change (t ^ i * (t - 1)⁻¹) * ((t - 1)⁻¹ * f i) =
    (t - 1)⁻¹ * ((t ^ i * (t - 1)⁻¹) * f i)
  ring⟩

lemma commute_XC : Commute ⁅XC, YC⁆ XC := by
  apply Subtype.ext
  change Commute ⁅X, Y⁆ X
  rw [commutator_eq XY]
  exact TX

lemma commute_YC : Commute ⁅XC, YC⁆ YC := by
  apply Subtype.ext
  change Commute ⁅X, Y⁆ Y
  rw [commutator_eq XY]
  exact TY

noncomputable def actionC : H →* C := presentationMap XC YC commute_XC commute_YC

noncomputable def action : H →* E := C.subtype.comp actionC

lemma action_y : action (PresentedGroup.of 1) = Y :=
  congrArg (fun e : C => e.val) (presentationMap_y XC YC commute_XC commute_YC)

lemma action_x : action (PresentedGroup.of 0) = X :=
  congrArg (fun e : C => e.val) (presentationMap_x XC YC commute_XC commute_YC)

lemma action_z : action z = T := by
  rw [z, map_commutatorElement, action_x, action_y, commutator_eq XY]

lemma action_comm_D (h : H) (f : V) : D (action h f) = action h (D f) := by
  have hh : action h ∈ C := (actionC h).property
  have he := Subgroup.mem_centralizer_singleton_iff.mp hh
  exact congrArg (fun e : E => e f) he.symm

noncomputable def base (i : ℤ) : K := if i = 0 then 1 else 0

lemma D_base : D base = Y base := by
  funext i
  change (t - 1)⁻¹ * base i = (t ^ i * (t - 1)⁻¹) * base i
  by_cases h : i = 0
  · subst i
    simp
  · simp [base, h]

noncomputable def S : AddSubgroup V :=
  AddSubgroup.closure (Set.range fun h : H => action h base)

lemma action_stable (h : H) (f : V) (hf : f ∈ S) : action h f ∈ S := by
  have hs : S ≤ S.comap (action h).toLinearMap.toAddMonoidHom := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨k, rfl⟩
    change action h (action k base) ∈ S
    apply AddSubgroup.subset_closure
    exact ⟨h * k, by
      change action (h * k) base = _
      rw [map_mul, LinearEquiv.mul_apply]⟩
  exact hs hf

lemma D_stable (f : V) (hf : f ∈ S) : D f ∈ S := by
  have hs : S ≤ S.comap D.toLinearMap.toAddMonoidHom := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨k, rfl⟩
    change D (action k base) ∈ S
    rw [action_comm_D, D_base, ← action_y]
    apply AddSubgroup.subset_closure
    exact ⟨k * PresentedGroup.of 1, by
      change action (k * PresentedGroup.of 1) base = _
      rw [map_mul, LinearEquiv.mul_apply]⟩
  exact hs hf

noncomputable def a : S :=
  ⟨base, AddSubgroup.subset_closure ⟨1, by
    change action 1 base = base
    rw [map_one]
    rfl⟩⟩

noncomputable def restricted (h : H) : S ≃ₗ[ℤ] S :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun b => ⟨action h b.val, action_stable h b.val b.property⟩
      invFun := fun b => ⟨action h⁻¹ b.val, action_stable h⁻¹ b.val b.property⟩
      left_inv := by
        intro b
        apply Subtype.ext
        change action h⁻¹ (action h b.val) = b.val
        rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := by
        intro b
        apply Subtype.ext
        change action h (action h⁻¹ b.val) = b.val
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      map_add' := by
        intro b c
        apply Subtype.ext
        exact map_add (action h) b.val c.val }

noncomputable def ρ : H →* (S ≃ₗ[ℤ] S) where
  toFun := restricted
  map_one' := by
    apply LinearEquiv.ext
    intro b
    apply Subtype.ext
    change action 1 b.val = b.val
    rw [map_one]
    rfl
  map_mul' h k := by
    apply LinearEquiv.ext
    intro b
    apply Subtype.ext
    change action (h * k) b.val = action h (action k b.val)
    rw [map_mul, LinearEquiv.mul_apply]

lemma cyclic : AddSubgroup.closure (Set.range fun h : H => ρ h a) = ⊤ := by
  let B : AddSubgroup S := AddSubgroup.closure (Set.range fun h : H => ρ h a)
  have hS : S ≤ B.map S.subtype := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨h, rfl⟩
    exact AddSubgroup.mem_map.mpr ⟨ρ h a, AddSubgroup.subset_closure ⟨h, rfl⟩, rfl⟩
  apply top_unique
  intro b _
  obtain ⟨c, hc, he⟩ := AddSubgroup.mem_map.mp (hS b.property)
  have eq : c = b := Subtype.ext he
  exact eq ▸ hc

lemma torsion : IsAddTorsion S := by
  intro b
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, ?_⟩
  apply Subtype.ext
  funext i
  change 2 • b.val i = (0 : K)
  rw [nsmul_eq_mul, CharP.cast_eq_zero K 2, zero_mul]

lemma central_pow (n : ℕ) (b : S) (i : ℤ) :
    ((ρ z ^ n) b).val i = t ^ n * b.val i := by
  induction n with
  | zero =>
    change b.val i = _
    rw [pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    change action z (((ρ z ^ n) b).val) i = _
    rw [action_z]
    change t * (((ρ z ^ n) b).val i) = _
    rw [ih, pow_succ', mul_assoc]

lemma central_not_finite_order : ¬ IsOfFinOrder (ρ z) := by
  intro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have hp := central_pow n a 0
  rw [he] at hp
  change base 0 = t ^ n * base 0 at hp
  have hh : (1 : K) = t ^ n * 1 := by simpa [base] using hp
  exact t_pow_ne_one n hn (by simpa only [mul_one] using hh.symm)

lemma not_fg : ¬ AddGroup.FG S := by
  intro h
  let : AddGroup.FG S := h
  let : Finite S := AddCommGroup.finite_of_fg_isAddTorsion S torsion
  let : Finite (S ≃ₗ[ℤ] S) :=
    Finite.of_injective (fun e : S ≃ₗ[ℤ] S => (e : S → S)) DFunLike.coe_injective
  exact central_not_finite_order (isOfFinOrder_of_finite (ρ z))

lemma diff_surjective : Function.Surjective (fun b : S => ρ z b - b) := by
  intro b
  refine ⟨⟨D b.val, D_stable b.val b.property⟩, ?_⟩
  apply Subtype.ext
  funext i
  change action z (D b.val) i - D b.val i = b.val i
  rw [action_z]
  change t * ((t - 1)⁻¹ * b.val i) - (t - 1)⁻¹ * b.val i = b.val i
  rw [← sub_one_mul, ← mul_assoc, mul_inv_cancel₀ t_sub_one_ne_zero, one_mul]

end MO499111

theorem OMA.solution : type_of% @OMA.S_mo_499111.main := by
  refine ⟨MO499111.S, inferInstance, MO499111.ρ, MO499111.torsion,
    ⟨MO499111.a, MO499111.cyclic⟩, MO499111.not_fg, MO499111.central_not_finite_order, ?_⟩
  rw [Set.range_eq_univ.mpr MO499111.diff_surjective, AddSubgroup.closure_univ, AddSubgroup.index_top]
  decide
