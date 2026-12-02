import OMAStatements.S_mo_446769

/-!
The quotient with `xy = -yx` and `x² = y³` has basis
`1, y, x, y², yx, y³, y²x, y⁴, y⁵`.
The coefficient of `y⁵` gives a nondegenerate multiplication pairing.
-/

namespace OMA.Mo446769

open OMA.S_mo_446769

private abbrev A := FreeAlgebra ℚ (Fin 2)
private noncomputable abbrev X₀ : A := X ℚ 0
private noncomputable abbrev X₁ : A := X ℚ 1
private noncomputable abbrev u : A := X₀ ^ 2 - X₁ ^ 3
private noncomputable abbrev I : TwoSidedIdeal A := relIdeal ℚ (-1) u
private noncomputable abbrev B := I.ringCon.Quotient
private noncomputable abbrev π : A →ₐ[ℚ] B := I.ringCon.mkₐ ℚ
private noncomputable abbrev x : B := π X₀
private noncomputable abbrev y : B := π X₁

private lemma quotient_eq_zero (a : A) : π a = 0 ↔ a ∈ I := by
  change a ∈ TwoSidedIdeal.ker I.ringCon.mk' ↔ _
  rw [TwoSidedIdeal.ker_ringCon_mk']

private lemma xy : x * y = -(y * x) := by
  have h := (quotient_eq_zero (X₀ * X₁ - (-1 : ℚ) • (X₁ * X₀))).2
    (TwoSidedIdeal.subset_span (by simp))
  simpa only [map_sub, map_mul, map_smul, neg_one_smul, map_neg, sub_eq_zero] using h

private lemma x_sq : x ^ 2 = y ^ 3 := by
  have h := (quotient_eq_zero u).2 (TwoSidedIdeal.subset_span (by simp))
  simpa only [u, map_sub, map_pow, sub_eq_zero] using h

private lemma xy_sq : x * y ^ 2 = y ^ 2 * x := by
  calc
    x * y ^ 2 = (x * y) * y := by rw [pow_two, mul_assoc]
    _ = (-(y * x)) * y := congrArg (· * y) xy
    _ = -(y * (x * y)) := by rw [neg_mul, mul_assoc]
    _ = y ^ 2 * x := by rw [xy, mul_neg, neg_neg, pow_two, mul_assoc]

private lemma y_cube_x : y ^ 3 * x = 0 := by
  have hc : x * y ^ 3 = y ^ 3 * x := by rw [← x_sq, pow_two, mul_assoc]
  have ha : x * y ^ 3 = -(y ^ 3 * x) := by
    calc
      x * y ^ 3 = (x * y ^ 2) * y := by rw [pow_succ y 2, mul_assoc]
      _ = y ^ 2 * (x * y) := by rw [xy_sq, mul_assoc]
      _ = -(y ^ 3 * x) := by rw [xy, mul_neg, ← mul_assoc, ← pow_succ]
  have h : (2 : ℚ) • (y ^ 3 * x) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (hc.symm.trans ha)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

private lemma y_six : y ^ 6 = 0 := by
  calc
    y ^ 6 = y ^ 3 * y ^ 3 := pow_add y 3 3
    _ = y ^ 3 * x ^ 2 := congrArg (y ^ 3 * ·) x_sq.symm
    _ = (y ^ 3 * x) * x := by rw [pow_two, mul_assoc]
    _ = 0 := by rw [y_cube_x, zero_mul]

private abbrev V := Fin 9 → ℚ
private abbrev EndV := Module.End ℚ V

private def xAction : EndV where
  toFun v := ![0, 0, v 0, 0, -v 1, v 2, v 3, -v 4, v 6]
  map_add' v w := by
    funext j
    fin_cases j <;> simp [Pi.add_apply, add_comm]
  map_smul' c v := by
    funext j
    fin_cases j <;> simp [Pi.smul_apply]

private def yAction : EndV where
  toFun v := ![0, v 0, 0, v 1, v 2, v 3, v 4, v 5, v 7]
  map_add' v w := by
    funext j
    fin_cases j <;> simp [Pi.add_apply]
  map_smul' c v := by
    funext j
    fin_cases j <;> simp [Pi.smul_apply]

private noncomputable def act : A →ₐ[ℚ] EndV :=
  FreeAlgebra.lift ℚ ![xAction, yAction]

@[simp] private lemma act_X₀ : act X₀ = xAction := by simp [act]
@[simp] private lemma act_X₁ : act X₁ = yAction := by simp [act]

private lemma action_anticommutes : xAction * yAction = -(yAction * xAction) := by
  apply LinearMap.ext
  intro v
  funext j
  fin_cases j <;> simp [Module.End.mul_apply, xAction, yAction]

private lemma action_square : xAction ^ 2 = yAction ^ 3 := by
  apply LinearMap.ext
  intro v
  funext j
  fin_cases j <;> simp [pow_succ, Module.End.mul_apply, xAction, yAction]

private lemma rel_le_ker : I ≤ TwoSidedIdeal.ker act.toRingHom := by
  apply TwoSidedIdeal.span_le.mpr
  intro a ha
  change a ∈ ({X₀ * X₁ - (-1 : ℚ) • (X₁ * X₀), u} : Set A) at ha
  rcases ha with ha | ha
  · rw [ha]
    apply (TwoSidedIdeal.mem_ker _).mpr
    change act _ = 0
    simp [action_anticommutes]
  · have he : a = u := ha
    rw [he]
    apply (TwoSidedIdeal.mem_ker _).mpr
    change act _ = 0
    simp [u, action_square]

private noncomputable def representation : B →ₐ[ℚ] EndV :=
  I.ringCon.liftₐ act (by
    intro a b hab
    have hh := rel_le_ker ((TwoSidedIdeal.rel_iff I a b).mp hab)
    change act a = act b
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, sub_eq_zero] using
      ((TwoSidedIdeal.mem_ker _).mp hh))

@[simp] private lemma representation_π (a : A) : representation (π a) = act a := rfl

private noncomputable def monomial : Fin 9 → B :=
  ![1, y, x, y ^ 2, y * x, y ^ 3, y ^ 2 * x, y ^ 4, y ^ 5]

private noncomputable def unpack : V →ₗ[ℚ] B where
  toFun v := ∑ i, v i • monomial i
  map_add' v w := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Pi.smul_apply, smul_smul, Finset.smul_sum]

private lemma unpack_apply (v : V) :
    unpack v = v 0 • 1 + v 1 • y + v 2 • x + v 3 • y ^ 2 + v 4 • (y * x) +
      v 5 • y ^ 3 + v 6 • (y ^ 2 * x) + v 7 • y ^ 4 + v 8 • y ^ 5 := by
  simp [unpack, monomial, Fin.sum_univ_succ, add_assoc]

private lemma unpack_yAction (v : V) : unpack (yAction v) = y * unpack v := by
  have hp (n : ℕ) : y * y ^ n = y ^ (n + 1) := (pow_succ' y n).symm
  have h₂ : y * (y * x) = y ^ 2 * x := by rw [← mul_assoc, pow_two]
  have h₃ : y * (y ^ 2 * x) = 0 := by rw [← mul_assoc, hp, y_cube_x]
  have hy : y * y = y ^ 2 := (pow_two y).symm
  simp [unpack_apply, yAction, -RingCon.mkₐ_apply, mul_add, hy, hp, h₂, h₃, y_six]

private lemma unpack_xAction (v : V) : unpack (xAction v) = x * unpack v := by
  have h₃ : x * y ^ 3 = 0 := by rw [← x_sq, pow_two, ← mul_assoc, ← pow_two, x_sq, y_cube_x]
  have h₄ : x * y ^ 4 = 0 := by rw [pow_succ y 3, ← mul_assoc, h₃, zero_mul]
  have h₅ : x * y ^ 5 = 0 := by rw [pow_succ y 4, ← mul_assoc, h₄, zero_mul]
  have hxyx : x * (y * x) = -(y ^ 4) := by
    rw [← mul_assoc, xy, neg_mul, mul_assoc, ← pow_two, x_sq, ← pow_succ']
  have hxy₂x : x * (y ^ 2 * x) = y ^ 5 := by
    rw [← mul_assoc, xy_sq, mul_assoc, ← pow_two, x_sq, ← pow_add]
  have hxx : x * x = y ^ 3 := (pow_two x).symm.trans x_sq
  simp [unpack_apply, xAction, -RingCon.mkₐ_apply, mul_add, xy,
    hxx, xy_sq, hxyx, hxy₂x, h₃, h₄, h₅]

private lemma unpack_act (a : A) (v : V) : unpack (act a v) = π a * unpack v := by
  induction a using FreeAlgebra.induction generalizing v with
  | grade0 c =>
    simp only [AlgHom.commutes]
    change unpack (c • v) = algebraMap ℚ B c * unpack v
    rw [map_smul, Algebra.smul_def]
  | grade1 i =>
    fin_cases i
    · change unpack (act X₀ v) = x * unpack v
      rw [act_X₀]
      exact unpack_xAction v
    · change unpack (act X₁ v) = y * unpack v
      rw [act_X₁]
      exact unpack_yAction v
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, ha, hb, mul_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb, add_mul]

private def e₀ : V := ![1, 0, 0, 0, 0, 0, 0, 0, 0]

private noncomputable def coordinates : B →ₗ[ℚ] V :=
  (LinearMap.applyₗ (R := ℚ) (M₂ := V) e₀).comp representation.toLinearMap

private lemma unpack_coordinates (a : B) : unpack (coordinates a) = a := by
  obtain ⟨b, rfl⟩ := RingCon.mkₐ_surjective (α := ℚ) I.ringCon a
  change unpack (representation (π b) e₀) = π b
  rw [representation_π, unpack_act]
  simp [unpack_apply, e₀]

private abbrev augmentation : A →ₐ[ℚ] ℚ := FreeAlgebra.algebraMapInv

private lemma aug_mem (a : A) : a ∈ augIdeal ℚ ↔ augmentation a = 0 := Iff.rfl

private lemma aug_X (i : Fin 2) : X ℚ i ∈ augIdeal ℚ := by
  simp [aug_mem, augmentation, FreeAlgebra.algebraMapInv]

private lemma aug_mul_left (a b : A) (hb : b ∈ augIdeal ℚ) : a * b ∈ augIdeal ℚ := by
  simp [aug_mem, (aug_mem b).mp hb]

private lemma aug_mul_right (a b : A) (ha : a ∈ augIdeal ℚ) : a * b ∈ augIdeal ℚ := by
  simp [aug_mem, (aug_mem a).mp ha]

private lemma aug_sq_mul_left (a b : A) (hb : b ∈ augIdeal ℚ ^ 2) :
    a * b ∈ augIdeal ℚ ^ 2 := by
  rw [pow_two] at hb ⊢
  refine Submodule.mul_induction_on hb ?_ ?_
  · intro c hc d hd
    rw [← mul_assoc]
    exact Submodule.mul_mem_mul (aug_mul_left a c hc) hd
  · intro c d hc hd
    rw [mul_add]
    exact add_mem hc hd

private lemma aug_sq_mul_right (a b : A) (ha : a ∈ augIdeal ℚ ^ 2) :
    a * b ∈ augIdeal ℚ ^ 2 := by
  rw [pow_two] at ha ⊢
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro c hc d hd
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hc (aug_mul_right d b hd)
  · intro c d hc hd
    rw [add_mul]
    exact add_mem hc hd

private lemma rel_le_aug_sq : (I : Set A) ⊆ (augIdeal ℚ ^ 2 : Submodule ℚ A) := by
  let J : Submodule ℚ A := augIdeal ℚ ^ 2
  let J' : TwoSidedIdeal A := TwoSidedIdeal.mk' (J : Set A) J.zero_mem
    (fun hx hy => J.add_mem hx hy) (fun hx => J.neg_mem hx)
    (fun {a b} hb => aug_sq_mul_left a b hb)
    (fun {a b} ha => aug_sq_mul_right a b ha)
  have hJ' (a : A) : a ∈ J' ↔ a ∈ J := by simp [J']
  have h : I ≤ J' := by
    refine TwoSidedIdeal.span_le.mpr ?_
    intro a ha
    change a ∈ J'
    apply (hJ' a).mpr
    change a ∈ ({X₀ * X₁ - (-1 : ℚ) • (X₁ * X₀), u} : Set A) at ha
    rcases ha with ha | ha
    · rw [ha]
      change _ ∈ augIdeal ℚ ^ 2
      rw [pow_two]
      exact sub_mem (Submodule.mul_mem_mul (aug_X 0) (aug_X 1))
        (Submodule.smul_mem _ _ (Submodule.mul_mem_mul (aug_X 1) (aug_X 0)))
    · have he : a = u := ha
      rw [he]
      change X₀ ^ 2 - X₁ ^ 3 ∈ augIdeal ℚ ^ 2
      have hy : X₁ ^ 3 ∈ augIdeal ℚ ^ 2 := by
        rw [pow_succ X₁ 2]
        exact aug_sq_mul_right _ _ (Submodule.pow_mem_pow (augIdeal ℚ) (aug_X 1) 2)
      exact sub_mem (Submodule.pow_mem_pow (augIdeal ℚ) (aug_X 0) 2) hy
  intro a ha
  exact (hJ' a).mp (h ha)

/-- The basis is ordered so that either generator moves each vector to higher indices. -/
private def VanishesBelow (k : ℕ) (v : V) : Prop :=
  ∀ j : Fin 9, j.val < k → v j = 0

private lemma xAction_below (k : ℕ) (v : V) (hv : VanishesBelow k v) :
    VanishesBelow (k + 1) (xAction v) := by
  intro j hj
  fin_cases j <;> simp [xAction] at ⊢
  all_goals
    apply hv
    simp only at hj
    omega

private lemma yAction_below (k : ℕ) (v : V) (hv : VanishesBelow k v) :
    VanishesBelow (k + 1) (yAction v) := by
  intro j hj
  fin_cases j <;> simp [yAction] at ⊢
  all_goals
    apply hv
    simp only at hj
    omega

private lemma act_leading (a : A) (k : ℕ) (v : V) (hv : VanishesBelow k v)
    (j : Fin 9) (hj : j.val ≤ k) : act a v j = augmentation a * v j := by
  induction a using FreeAlgebra.induction generalizing v j with
  | grade0 c =>
    simp only [AlgHom.commutes, Algebra.algebraMap_self_apply]
    rfl
  | grade1 i =>
    change act (X ℚ i) v j = augmentation (X ℚ i) * v j
    rw [(aug_mem _).mp (aug_X i), zero_mul]
    fin_cases i
    · change act X₀ v j = 0
      rw [act_X₀]
      exact xAction_below k v hv j (by omega)
    · change act X₁ v j = 0
      rw [act_X₁]
      exact yAction_below k v hv j (by omega)
  | mul a b ha hb =>
    have hbv : VanishesBelow k (act b v) := by
      intro i hi
      rw [hb v hv i (by omega), hv i hi, mul_zero]
    rw [map_mul, Module.End.mul_apply, ha _ hbv j hj, hb v hv j hj, map_mul, mul_assoc]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, ha v hv j hj, hb v hv j hj,
      map_add, add_mul]

private lemma aug_power_action (n : ℕ) (a : A) (ha : a ∈ augIdeal ℚ ^ n) :
    ∀ k v, VanishesBelow k v → VanishesBelow (k + n) (act a v) := by
  induction n generalizing a with
  | zero =>
    intro k v hv i hi
    have hi' : i.val < k := by simpa using hi
    rw [act_leading a k v hv i (by omega), hv i hi', mul_zero]
  | succ n ih =>
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro a ha b hb k v hv i hi
      rw [map_mul, Module.End.mul_apply,
        act_leading a (k + n) (act b v) (ih b hb k v hv) i (by omega),
        (aug_mem _).mp ha, zero_mul]
    · intro a b ha hb k v hv i hi
      rw [map_add, LinearMap.add_apply, Pi.add_apply, ha k v hv i hi, hb k v hv i hi, zero_add]

private lemma admissible : IsAdmissible ℚ I := by
  refine ⟨9, by decide, ?_, rel_le_aug_sq⟩
  intro a ha
  apply (quotient_eq_zero a).mp
  have h : act a e₀ = 0 := by
    funext j
    exact aug_power_action 9 a ha 0 e₀ (by simp [VanishesBelow]) j j.isLt
  have hc : coordinates (π a) = 0 := by
    change representation (π a) e₀ = 0
    rw [representation_π, h]
  rw [← unpack_coordinates (π a), hc, map_zero]

private noncomputable def coefficient : B →ₗ[ℚ] ℚ :=
  (LinearMap.proj 8).comp coordinates

/-- Complementary basis monomials recover the coordinates from the top coefficient. -/
private lemma detects_coordinate (i : Fin 9) (v : V) :
    ∃ b : B, v i ≠ 0 → representation b v 8 ≠ 0 := by
  let b : Fin 9 → B := ![y ^ 5, y ^ 4, y ^ 2 * x, y ^ 3, y * x, y ^ 2, x, y, 1]
  refine ⟨b i, ?_⟩
  fin_cases i <;>
    simp [b, -RingCon.mkₐ_apply, pow_succ, Module.End.mul_apply, xAction, yAction]

private lemma frobenius : IsFrobenius ℚ B := by
  let : FiniteDimensional ℚ B :=
    FiniteDimensional.of_injective coordinates (Function.LeftInverse.injective unpack_coordinates)
  let pairing : LinearMap.BilinForm ℚ B := (LinearMap.mul ℚ B).compr₂ coefficient
  have hs : pairing.SeparatingRight := by
    intro a h
    by_contra ha
    have hc : coordinates a ≠ 0 := by
      intro he
      rw [← unpack_coordinates a, he, map_zero] at ha
      exact ha rfl
    have hi : ∃ i : Fin 9, coordinates a i ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    obtain ⟨i, hi⟩ := hi
    obtain ⟨b, hb⟩ := detects_coordinate i (coordinates a)
    have hb' : pairing b a ≠ 0 := by
      change representation (b * a) e₀ 8 ≠ 0
      rw [map_mul, Module.End.mul_apply]
      exact hb hi
    exact hb' (h b)
  have hn := LinearMap.BilinForm.Nondegenerate.ofSeparatingRight hs
  refine ⟨inferInstance, coefficient, ?_, ?_⟩
  · intro a ha
    by_contra! h
    exact ha (hn.1 a h)
  · intro a ha
    by_contra! h
    exact ha (hn.2 a h)

end OMA.Mo446769

open OMA.Mo446769 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446769.main) := by
  intro h
  exact h ℚ (-1) u (by norm_num) admissible frobenius
