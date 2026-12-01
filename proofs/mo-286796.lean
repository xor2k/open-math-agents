import OMAStatements.S_mo_286796

open OMA.S_mo_286796
open WeierstrassCurve.Affine

section
variable {F : Type} [Field F] [CharP F 3]

private lemma three_zero : (3 : F) = 0 := CharP.cast_eq_zero F 3

private lemma model_nonsingular (x y : F) :
    (model F).toAffine.Nonsingular x y ↔ (y - 1) ^ 2 = x ^ 3 ∧ y ≠ 1 := by
  have h3 : (3 : F) = 0 := three_zero
  have he : (model F).toAffine.Equation x y ↔ (y - 1) ^ 2 = x ^ 3 := by
    rw [equation_iff]
    simp [model]
    constructor <;> intro h
    · linear_combination h + (-2 - y) * h3
    · linear_combination h + (y + 2) * h3
  have hn : y = -y - 1 ↔ y = 1 := by
    constructor <;> intro h
    · linear_combination -h + y * h3
    · rw [h]
      linear_combination h3
  rw [nonsingular_iff, he]
  simp [model, h3, hn]

private lemma model_negY (x z : F) :
    (model F).toAffine.negY x (1 + z) = 1 - z := by
  simp [WeierstrassCurve.Affine.negY, model]
  linear_combination -(three_zero (F := F))

/-- With `u = 1/t`, a nonzero parameter gives the point `(u^2, 1 + u^3)`. -/
private def affineParam (u : F) (hu : u ≠ 0) : (model F).toAffine.Point :=
  .some (u ^ 2) (1 + u ^ 3) <| (model_nonsingular ..).2
    ⟨by ring, by simp [pow_ne_zero 3 hu]⟩

variable [DecidableEq F]

private def param (t : F) : (model F).toAffine.Point :=
  if ht : t = 0 then 0 else affineParam t⁻¹ (inv_ne_zero ht)

private lemma param_zero : param (0 : F) = 0 := by simp [param]

private lemma param_of_ne {t : F} (ht : t ≠ 0) :
    param t = affineParam t⁻¹ (inv_ne_zero ht) := dif_neg ht

private lemma param_bijective : Function.Bijective (param (F := F)) := by
  constructor
  · intro t s h
    have read_param : ∀ t : F,
        (match param t with | .zero => 0 | .some x y _ => x / (y - 1)) = t := by
      intro r
      by_cases hr : r = 0
      · subst r
        rw [param_zero]
      · rw [param_of_ne hr]
        change r⁻¹ ^ 2 / (1 + r⁻¹ ^ 3 - 1) = r
        rw [add_sub_cancel_left]
        field_simp
    rw [← read_param t, ← read_param s, h]
  · intro P
    cases P with
    | zero => exact ⟨0, param_zero⟩
    | some x y h =>
      obtain ⟨he, hy⟩ := (model_nonsingular x y).1 h
      have hx : x ≠ 0 := by
        intro hz
        rw [hz, zero_pow (by decide : 3 ≠ 0)] at he
        exact (pow_ne_zero 2 (sub_ne_zero.mpr hy)) he
      let u := (y - 1) / x
      have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hy) hx
      have hx' : u ^ 2 = x := by
        dsimp [u]
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hx), he]
        ring
      have hy' : 1 + u ^ 3 = y := by
        rw [pow_succ, hx']
        dsimp [u]
        field_simp
        ring
      refine ⟨u⁻¹, ?_⟩
      rw [param_of_ne (inv_ne_zero hu)]
      simp [affineParam, hx', hy']

private lemma param_neg (t : F) : param (-t) = -param t := by
  by_cases ht : t = 0
  · simp [ht, param_zero]
  · rw [param_of_ne ht, param_of_ne (neg_ne_zero.mpr ht)]
    simp only [affineParam, Point.neg_some, Point.some.injEq, model_negY, inv_neg]
    constructor <;> ring

private lemma affineParam_double (u : F) (hu : u ≠ 0) :
    affineParam u hu + affineParam u hu = -affineParam u hu := by
  have hy : 1 + u ^ 3 ≠ (model F).toAffine.negY (u ^ 2) (1 + u ^ 3) := by
    rw [model_negY]
    intro h
    apply pow_ne_zero 3 hu
    linear_combination -h + u ^ 3 * (three_zero (F := F))
  have hs : (model F).toAffine.slope (u ^ 2) (u ^ 2) (1 + u ^ 3) (1 + u ^ 3) = 0 := by
    rw [slope_of_Y_ne rfl hy]
    simp [model, three_zero]
  simp only [affineParam, Point.add_self_of_Y_ne' hy, neg_inj, Point.some.injEq,
    hs, addX, negAddY]
  constructor
  · simp [model]
    linear_combination -(u ^ 2) * (three_zero (F := F))
  · ring

/-- The secant slope is `u + v - w` when `u v = (u + v) w`. -/
private lemma affineParam_add (u v w : F) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : u ^ 2 ≠ v ^ 2) (h : u * v = (u + v) * w) :
    affineParam u hu + affineParam v hv = affineParam w hw := by
  have hs : (model F).toAffine.slope (u ^ 2) (v ^ 2) (1 + u ^ 3) (1 + v ^ 3) =
      u + v - w := by
    rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    linear_combination -(u - v) * h
  have hx' : (model F).toAffine.addX (u ^ 2) (v ^ 2) (u + v - w) = w ^ 2 := by
    simp [model]
    linear_combination 2 * h
  simp only [affineParam, Point.add_of_X_ne hx, Point.some.injEq, hs, addY, negAddY, hx',
    true_and]
  have hneg : (model F).toAffine.negY (w ^ 2)
      ((u + v - w) * (w ^ 2 - u ^ 2) + (1 + u ^ 3)) =
      1 - ((u + v - w) * (w ^ 2 - u ^ 2) + u ^ 3) := by
    rw [show (u + v - w) * (w ^ 2 - u ^ 2) + (1 + u ^ 3) =
      1 + ((u + v - w) * (w ^ 2 - u ^ 2) + u ^ 3) by ring, model_negY]
  rw [hneg]
  linear_combination (u + w) * h

private lemma param_add (t s : F) : param (t + s) = param t + param s := by
  by_cases ht : t = 0
  · simp [ht, param_zero]
  by_cases hs : s = 0
  · simp [hs, param_zero]
  by_cases hsum : t + s = 0
  · have hs' : s = -t := eq_neg_of_add_eq_zero_right hsum
    rw [hsum, param_zero, hs', param_neg, add_neg_cancel]
  by_cases he : t = s
  · subst s
    have hdouble : t + t = -t := by
      linear_combination t * (three_zero (F := F))
    rw [hdouble, param_neg, param_of_ne ht, affineParam_double]
  have hx : t⁻¹ ^ 2 ≠ s⁻¹ ^ 2 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact he (inv_injective h)
    · rw [← inv_neg] at h
      exact hsum (by rw [inv_injective h, neg_add_cancel])
  rw [param_of_ne ht, param_of_ne hs, param_of_ne hsum]
  symm
  apply affineParam_add _ _ _ _ _ _ hx
  field_simp
  ring

end

theorem OMA.solution : type_of% @OMA.S_mo_286796.main := by
  refine ⟨?_, ?_⟩
  · change Squarefree (3 : ℕ)
    exact (by decide : Nat.Prime 3).prime.squarefree
  · intro F _ _ _
    let e : F ≃+ (model F).toAffine.Point :=
      { Equiv.ofBijective param param_bijective with map_add' := param_add }
    refine ⟨⟨e.symm⟩, fun P => e.symm.injective ?_⟩
    rw [map_nsmul, map_zero, nsmul_eq_mul, CharP.cast_eq_zero F 3, zero_mul]
