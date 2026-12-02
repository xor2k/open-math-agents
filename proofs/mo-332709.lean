import OMAStatements.S_mo_332709

/-!
Use the tensor-product multiplication suggested by Yemon Choi in the MathOverflow
discussion of question 332709, with a degenerate pairing on two copies of `ℂ²`.
In matrix coordinates this is `a P b` for `P = diag(1, 0)`. The lower-right
corner is an annihilator ideal.
-/

namespace OMA.P_mo_332709

open OMA.S_mo_332709

noncomputable section

private def Sandwich := Fin 2 → Fin 2 → ℂ

private instance : NormedAddCommGroup Sandwich :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℂ))

private instance : NormedSpace ℂ Sandwich :=
  inferInstanceAs (NormedSpace ℂ (Fin 2 → Fin 2 → ℂ))

private instance : CompleteSpace Sandwich :=
  inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → ℂ))

private def sandwichMul (a b : Sandwich) : Sandwich :=
  fun i j => a i 0 * b 0 j

private instance : NonUnitalRing Sandwich where
  __ := (inferInstance : AddCommGroup Sandwich)
  mul := sandwichMul
  mul_assoc a b c := by
    funext i j
    exact mul_assoc (a i 0) (b 0 0) (c 0 j)
  left_distrib a b c := by
    funext i j
    exact mul_add (a i 0) (b 0 j) (c 0 j)
  right_distrib a b c := by
    funext i j
    exact add_mul (a i 0) (b i 0) (c 0 j)
  zero_mul a := by
    funext i j
    exact zero_mul (a 0 j)
  mul_zero a := by
    funext i j
    exact mul_zero (a i 0)

private lemma sandwich_mul_apply (a b : Sandwich) (i j : Fin 2) :
    (a * b) i j = a i 0 * b 0 j := rfl

private lemma sandwich_add_apply (a b : Sandwich) (i j : Fin 2) :
    (a + b) i j = a i j + b i j := rfl

private lemma sandwich_smul_apply (c : ℂ) (a : Sandwich) (i j : Fin 2) :
    (c • a) i j = c * a i j := rfl

private instance : NonUnitalNormedRing Sandwich where
  __ := (inferInstance : NonUnitalRing Sandwich)
  __ := (inferInstance : NormedAddCommGroup Sandwich)
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le a b := by
    have h := mul_nonneg (norm_nonneg a) (norm_nonneg b)
    refine (pi_norm_le_iff_of_nonneg h).2 fun i => ?_
    refine (pi_norm_le_iff_of_nonneg h).2 fun j => ?_
    rw [sandwich_mul_apply, norm_mul]
    exact mul_le_mul
      ((norm_le_pi_norm (a i) 0).trans (norm_le_pi_norm a i))
      ((norm_le_pi_norm (b 0) j).trans (norm_le_pi_norm b 0))
      (norm_nonneg _) (norm_nonneg _)

private instance : IsScalarTower ℂ Sandwich Sandwich where
  smul_assoc c a b := by
    funext i j
    exact mul_assoc c (a i 0) (b 0 j)

private instance : SMulCommClass ℂ Sandwich Sandwich where
  smul_comm c a b := by
    funext i j
    exact mul_left_comm c (a i 0) (b 0 j)

/-- The quotient retains the entries `(0,0)`, `(0,1)`, and `(1,0)`. -/
private def Truncated := Fin 3 → ℂ

private instance : NormedAddCommGroup Truncated :=
  inferInstanceAs (NormedAddCommGroup (Fin 3 → ℂ))

private instance : NormedSpace ℂ Truncated :=
  inferInstanceAs (NormedSpace ℂ (Fin 3 → ℂ))

private instance : CompleteSpace Truncated :=
  inferInstanceAs (CompleteSpace (Fin 3 → ℂ))

private abbrev leftIndex : Fin 3 → Fin 3 := ![0, 0, 2]

private abbrev rightIndex : Fin 3 → Fin 3 := ![0, 1, 0]

private def truncatedMul (a b : Truncated) : Truncated :=
  fun i => a (leftIndex i) * b (rightIndex i)

private instance : NonUnitalRing Truncated where
  __ := (inferInstance : AddCommGroup Truncated)
  mul := truncatedMul
  mul_assoc a b c := by
    funext i
    fin_cases i <;> exact mul_assoc _ _ _
  left_distrib a b c := by
    funext i
    exact mul_add (a (leftIndex i)) (b (rightIndex i)) (c (rightIndex i))
  right_distrib a b c := by
    funext i
    exact add_mul (a (leftIndex i)) (b (leftIndex i)) (c (rightIndex i))
  zero_mul a := by
    funext i
    exact zero_mul (a (rightIndex i))
  mul_zero a := by
    funext i
    exact mul_zero (a (leftIndex i))

private lemma truncated_mul_apply (a b : Truncated) (i : Fin 3) :
    (a * b) i = a (leftIndex i) * b (rightIndex i) := rfl

private instance : NonUnitalNormedRing Truncated where
  __ := (inferInstance : NonUnitalRing Truncated)
  __ := (inferInstance : NormedAddCommGroup Truncated)
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le a b := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))).2 ?_
    intro i
    rw [truncated_mul_apply, norm_mul]
    exact mul_le_mul (norm_le_pi_norm a (leftIndex i)) (norm_le_pi_norm b (rightIndex i))
      (norm_nonneg _) (norm_nonneg _)

private instance : IsScalarTower ℂ Truncated Truncated where
  smul_assoc c a b := by
    funext i
    exact mul_assoc c (a (leftIndex i)) (b (rightIndex i))

private instance : SMulCommClass ℂ Truncated Truncated where
  smul_comm c a b := by
    funext i
    exact mul_left_comm c (a (leftIndex i)) (b (rightIndex i))

private def forgetCorner : Sandwich →ₙₐ[ℂ] Truncated where
  toFun a := ![a 0 0, a 0 1, a 1 0]
  map_zero' := by
    funext i
    fin_cases i <;> rfl
  map_add' a b := by
    funext i
    fin_cases i <;> rfl
  map_mul' a b := by
    funext i
    fin_cases i <;> rfl
  map_smul' c a := by
    funext i
    fin_cases i <;> rfl

private lemma forgetCorner_surjective : Function.Surjective forgetCorner := by
  intro b
  refine ⟨![![b 0, b 1], ![b 2, 0]], ?_⟩
  funext i
  fin_cases i <;> rfl

private def sandwichCoord (i j : Fin 2) : Sandwich →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj i : Sandwich →L[ℂ] (Fin 2 → ℂ))

private lemma forgetCorner_continuous : Continuous forgetCorner := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (sandwichCoord 0 0).continuous
  · exact (sandwichCoord 0 1).continuous
  · exact (sandwichCoord 1 0).continuous

private def truncatedCoord (i : Fin 3) : Truncated →L[ℂ] ℂ :=
  ContinuousLinearMap.proj i

private def truncatedDerivation : Truncated →L[ℂ] (Truncated →L[ℂ] ℂ) :=
  (truncatedCoord 1).smulRight (truncatedCoord 2) -
    (truncatedCoord 2).smulRight (truncatedCoord 1)

private lemma truncatedDerivation_apply (a b : Truncated) :
    truncatedDerivation a b = a 1 * b 2 - a 2 * b 1 := rfl

private lemma truncatedDerivation_isDualDerivation : IsDualDerivation truncatedDerivation := by
  intro a b x
  simp only [truncatedDerivation_apply, truncated_mul_apply]
  change a 0 * b 1 * x 2 - a 2 * b 0 * x 1 =
    b 1 * (x 2 * a 0) - b 2 * (x 0 * a 1) +
      (a 1 * (b 2 * x 0) - a 2 * (b 0 * x 1))
  ring

private theorem not_weaklyAmenable_truncated : ¬ WeaklyAmenable Truncated := by
  intro h
  obtain ⟨f, hf⟩ := h truncatedDerivation truncatedDerivation_isDualDerivation
  let x : Truncated := ![0, 1, 0]
  let y : Truncated := ![0, 0, 1]
  have hxy : x * y = 0 := by
    funext i
    fin_cases i <;> exact zero_mul _
  have hyx : y * x = 0 := by
    funext i
    fin_cases i
    · exact zero_mul _
    · exact zero_mul _
    · exact mul_zero _
  have contra := hf x y
  rw [hxy, hyx, truncatedDerivation_apply, sub_self] at contra
  change (1 : ℂ) * 1 - 0 * 0 = 0 at contra
  norm_num at contra

private def matrixUnit (i j : Fin 2) : Sandwich :=
  fun k l => if k = i ∧ l = j then 1 else 0

private abbrev e : Sandwich := matrixUnit 0 0
private abbrev x : Sandwich := matrixUnit 0 1
private abbrev y : Sandwich := matrixUnit 1 0
private abbrev z : Sandwich := matrixUnit 1 1

private lemma sandwich_expand (a : Sandwich) :
    a = a 0 0 • e + a 0 1 • x + a 1 0 • y + a 1 1 • z := by
  funext i j
  simp only [sandwich_add_apply, sandwich_smul_apply]
  fin_cases i <;> fin_cases j <;> simp [e, x, y, z, matrixUnit]

private lemma mul_e (a : Sandwich) : a * e = a 0 0 • e + a 1 0 • y := by
  funext i j
  simp only [sandwich_mul_apply, sandwich_add_apply, sandwich_smul_apply]
  fin_cases i <;> fin_cases j <;> simp [e, y, matrixUnit]

private lemma e_mul (a : Sandwich) : e * a = a 0 0 • e + a 0 1 • x := by
  funext i j
  simp only [sandwich_mul_apply, sandwich_add_apply, sandwich_smul_apply]
  fin_cases i <;> fin_cases j <;> simp [e, x, matrixUnit]

private lemma x_mul_zero (a : Sandwich) : x * a = 0 := by
  funext i j
  rw [sandwich_mul_apply]
  have hx : x i 0 = 0 := by simp [x, matrixUnit]
  exact hx ▸ zero_mul _

private lemma mul_y_zero (a : Sandwich) : a * y = 0 := by
  funext i j
  rw [sandwich_mul_apply]
  have hy : y 0 j = 0 := by simp [y, matrixUnit]
  exact hy ▸ mul_zero _

private lemma y_mul_x : y * x = z := by
  funext i j
  rw [sandwich_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [x, y, z, matrixUnit]

private theorem weaklyAmenable_sandwich : WeaklyAmenable Sandwich := by
  intro D hD
  have hee : e * e = e := by
    rw [mul_e]
    change (1 : ℂ) • e + (0 : ℂ) • y = e
    simp
  have hex : e * x = x := by
    rw [e_mul]
    change (0 : ℂ) • e + (1 : ℂ) • x = x
    simp
  have hye : y * e = y := by
    rw [mul_e]
    change (0 : ℂ) • e + (1 : ℂ) • y = y
    simp
  have dee : D e e = 0 := by
    have h := hD e e e
    rw [hee] at h
    linear_combination -h
  have dxe : D x e = -D e x := by
    have h := hD x e e
    simp only [x_mul_zero, hex, hee, map_zero, zero_apply] at h
    linear_combination -h
  have dye : D y e = -D e y := by
    have h := hD e y e
    simp only [mul_y_zero, hee, hye, map_zero, zero_apply] at h
    linear_combination -h
  have dyx : D y x = -D x y := by
    have h := hD x y e
    simp only [x_mul_zero, hex, hye, map_zero, zero_apply] at h
    linear_combination -h
  have de (t : Sandwich) : D e t = t 1 0 * D e y + t 0 1 * D e x := by
    have h := hD e e t
    rw [hee, mul_e t, e_mul t] at h
    simpa only [map_add, map_smul, smul_eq_mul, dee, mul_zero, zero_add] using h
  have dx (t : Sandwich) : D x t = t 0 0 * (-D e x) + t 1 0 * D x y := by
    have h := hD e x t
    rw [hex, mul_e t, x_mul_zero t] at h
    simpa only [map_zero, add_zero, map_add, map_smul, smul_eq_mul, dxe] using h
  have dy (t : Sandwich) : D y t = t 0 0 * (-D e y) + t 0 1 * (-D x y) := by
    have h := hD y e t
    rw [hye, mul_y_zero t, e_mul t] at h
    simpa only [map_zero, zero_add, map_add, map_smul, smul_eq_mul, dye, dyx] using h
  have dz (t : Sandwich) : D z t = 0 := by
    simpa only [y_mul_x, x_mul_zero, mul_y_zero, map_zero, add_zero] using hD y x t
  let f : Sandwich →L[ℂ] ℂ :=
    (-D e x) • sandwichCoord 0 1 + (D e y) • sandwichCoord 1 0 + (D x y) • sandwichCoord 1 1
  have hf (a : Sandwich) : f a =
      (-D e x) * a 0 1 + D e y * a 1 0 + D x y * a 1 1 := rfl
  refine ⟨f, fun a t => ?_⟩
  calc
    D a t = a 0 0 * D e t + a 0 1 * D x t + a 1 0 * D y t + a 1 1 * D z t := by
      conv_lhs => rw [sandwich_expand a]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    _ = f (t * a) - f (a * t) := by
      rw [de t, dx t, dy t, dz t, hf (t * a), hf (a * t)]
      simp only [sandwich_mul_apply]
      ring

end

end OMA.P_mo_332709

open OMA.P_mo_332709 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332709.main) := by
  intro h
  exact not_weaklyAmenable_truncated
    (h Sandwich Truncated forgetCorner forgetCorner_continuous
      forgetCorner_surjective.denseRange weaklyAmenable_sandwich)
