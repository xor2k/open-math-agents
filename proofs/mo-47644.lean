import OMAStatements.S_mo_47644

namespace OMA.MO47644

open S_mo_47644
open scoped InnerProductSpace

private theorem raw_inner_impossible :
    ¬ ∃ C : ComplexBase, Enriches C (fun x y : ℂ => ⟪x, y⟫_ℂ) := by
  rintro ⟨C, hId, hComp⟩
  let _ : PartialOrder ℂ := C.order
  have hUnit : C.unit ≤ (0 : ℂ) := by simpa using hId 0
  have hZero : (0 : ℂ) ≤ C.tensor 0 0 := by
    simpa only [C.unit_left] using C.mono _ _ _ _ hUnit (le_refl (0 : ℂ))
  have hOne : (1 : ℂ) ≤ C.tensor 1 0 := by
    simpa only [C.unit_right] using C.mono _ _ _ _ (le_refl (1 : ℂ)) hUnit
  have throughZero : C.tensor 0 0 ≤ (1 : ℂ) := by
    simpa [RCLike.inner_apply] using hComp 1 0 1
  have toZero : C.tensor 1 0 ≤ (0 : ℂ) := by
    simpa [RCLike.inner_apply] using hComp 1 1 0
  exact zero_ne_one (le_antisymm (hZero.trans throughZero) (hOne.trans toZero))

/-- Extend the angular coordinate on `[0, 1]` affinely at both endpoints. -/
private noncomputable def angleCoordinate : ℝ ≃ ℝ where
  toFun r := if r < 0 then Real.pi / 2 - r else if 1 < r then 1 - r else Real.arccos r
  invFun t := if t < 0 then 1 - t else if Real.pi / 2 < t then Real.pi / 2 - t else Real.cos t
  left_inv r := by
    dsimp
    by_cases hr : r < 0
    · rw [if_pos hr, if_neg (by linarith [Real.pi_pos]), if_pos (by linarith)]
      ring
    by_cases hr' : 1 < r
    · rw [if_neg hr, if_pos hr', if_pos (by linarith)]
      ring
    rw [if_neg hr, if_neg hr', if_neg (not_lt.mpr (Real.arccos_nonneg r)),
      if_neg (not_lt.mpr (Real.arccos_le_pi_div_two.mpr (le_of_not_gt hr)))]
    exact Real.cos_arccos (by linarith) (le_of_not_gt hr')
  right_inv t := by
    dsimp
    by_cases ht : t < 0
    · rw [if_pos ht, if_neg (by linarith), if_pos (by linarith)]
      ring
    by_cases ht' : Real.pi / 2 < t
    · rw [if_neg ht, if_pos ht', if_pos (by linarith)]
      ring
    have hcos : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], le_of_not_gt ht'⟩
    rw [if_neg ht, if_neg ht', if_neg (not_lt.mpr hcos), if_neg (not_lt.mpr (Real.cos_le_one t))]
    exact Real.arccos_cos (le_of_not_gt ht) (by linarith [Real.pi_pos])

private noncomputable def coordinates : ℂ ≃ ℝᵒᵈ × ℝ :=
  Complex.equivRealProd.trans
    (Equiv.prodCongr (angleCoordinate.trans OrderDual.toDual) (Equiv.refl ℝ))

private lemma coordinates_real {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    coordinates (r : ℂ) = (OrderDual.toDual (Real.arccos r), 0) := by
  change (OrderDual.toDual (angleCoordinate r), 0) = _
  simp [angleCoordinate, not_lt.mpr h₀, not_lt.mpr h₁]

/-- Pull back the additive monoidal poset in angular and imaginary coordinates. -/
private noncomputable def base : ComplexBase where
  order := PartialOrder.lift coordinates coordinates.injective
  tensor a b := coordinates.symm (coordinates a + coordinates b)
  unit := coordinates.symm 0
  assoc a b c := by simp [add_assoc]
  unit_left a := by simp
  unit_right a := by simp
  mono a b c d hab hcd := by
    change coordinates a ≤ coordinates b at hab
    change coordinates c ≤ coordinates d at hcd
    change coordinates (coordinates.symm _) ≤ coordinates (coordinates.symm _)
    simpa only [Equiv.apply_symm_apply] using add_le_add hab hcd

private lemma exists_phase (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨star z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.star_def, Complex.norm_conj,
      Complex.norm_of_nonneg (norm_nonneg z), div_self hn]
  · rw [div_mul_eq_mul_div, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn)]

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def similarity (x y : H) : ℝ :=
  ‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖)

private lemma similarity_bounds (x y : H) : 0 ≤ similarity x y ∧ similarity x y ≤ 1 :=
  ⟨div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_le_one_of_le₀ (norm_inner_le_norm x y) (mul_nonneg (norm_nonneg _) (norm_nonneg _))⟩

private lemma similarity_self (x : H) (hx : x ≠ 0) : similarity x x = 1 := by
  simp [similarity, inner_self_eq_norm_sq_to_K, pow_two, norm_ne_zero_iff.mpr hx]

private lemma similarity_comm (x y : H) : similarity x y = similarity y x := by
  unfold similarity
  rw [norm_inner_symm x y, mul_comm ‖x‖ ‖y‖]

private lemma similarity_smul (x y : H) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    similarity (a • x) (b • y) = similarity x y := by
  simp [similarity, norm_smul, ha, hb]

open InnerProductGeometry in
/-- Choose phases relative to the middle vector and use the real angle inequality. -/
private lemma angle_triangle (x y z : H) :
    Real.arccos (similarity x z) ≤ Real.arccos (similarity x y) + Real.arccos (similarity y z) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have angle_formula (u v : H) :
      angle u v = Real.arccos ((⟪u, v⟫_ℂ).re / (‖u‖ * ‖v‖)) := rfl
  have angle_eq (v : H) (c : ℂ) (hc : ‖c‖ = 1)
      (h : c * ⟪y, v⟫_ℂ = (‖⟪y, v⟫_ℂ‖ : ℂ)) :
      angle y (c • v) = Real.arccos (similarity y v) := by
    rw [angle_formula, inner_smul_right, h, Complex.ofReal_re, norm_smul, hc, one_mul]
    rfl
  obtain ⟨a, ha, hax⟩ := exists_phase ⟪y, x⟫_ℂ
  obtain ⟨b, hb, hbz⟩ := exists_phase ⟪y, z⟫_ℂ
  calc
    Real.arccos (similarity x z) = Real.arccos (similarity (a • x) (b • z)) := by
      rw [similarity_smul x z ha hb]
    _ ≤ angle (a • x) (b • z) := by
      rw [angle_formula]
      exact Real.arccos_le_arccos
        (div_le_div_of_nonneg_right (Complex.re_le_norm _) (by positivity))
    _ ≤ angle (a • x) y + angle y (b • z) := angle_le_angle_add_angle _ _ _
    _ = _ := by rw [angle_comm (a • x) y, angle_eq x a ha hax, angle_eq z b hb hbz,
        similarity_comm y x]

private lemma coordinates_hom (x y : Projectivization ℂ H) :
    coordinates (rayHom x y) = (OrderDual.toDual (Real.arccos (similarity x.rep y.rep)), 0) :=
  coordinates_real (similarity_bounds x.rep y.rep).1 (similarity_bounds x.rep y.rep).2

end

end OMA.MO47644

open OMA.MO47644 OMA.S_mo_47644 in
theorem OMA.solution : type_of% @OMA.S_mo_47644.main := by
  refine ⟨raw_inner_impossible, base, ?_⟩
  intro H _ _ _
  constructor
  · intro x
    change coordinates (coordinates.symm 0) ≤ coordinates (rayHom x x)
    rw [Equiv.apply_symm_apply, coordinates_hom, similarity_self _ x.rep_nonzero, Real.arccos_one]
    exact le_rfl
  · intro x y z
    change coordinates (coordinates.symm (coordinates (rayHom x y) + coordinates (rayHom y z))) ≤
      coordinates (rayHom x z)
    simp only [Equiv.apply_symm_apply, coordinates_hom]
    exact ⟨angle_triangle x.rep y.rep z.rep, by simp⟩
