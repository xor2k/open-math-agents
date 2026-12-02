import OMAStatements.S_mo_364720

open OMA.S_mo_364720 WithLp
open scoped InnerProductSpace

private lemma space_ext {x y : Space} (h₁ : x.fst = y.fst)
    (h₂ : x.snd.fst = y.snd.fst) (h₃ : x.snd.snd = y.snd.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h₁ (WithLp.ofLp_injective 2 (Prod.ext h₂ h₃)))

private lemma half_add_half : half + half = 1 := by
  apply Complex.ext <;> norm_num [half, Complex.add_re, Complex.add_im]

private lemma half_ne_zero : half ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [half] at hr

private lemma star_half : star half = half := Complex.conj_ofReal _

private lemma norm_half : ‖half‖ = (1 / 2 : ℝ) := Complex.norm_of_nonneg (by norm_num)

private lemma sub_half_smul {E : Type*} [AddCommGroup E] [Module ℂ E] (x : E) :
    x - half • x = half • x := by
  apply sub_eq_iff_eq_add.mpr
  rw [← add_smul, half_add_half, one_smul]

private noncomputable def covariance : Space →ₗ[ℂ] Space where
  toFun x := toLp 2 (half • x.fst, toLp 2 (x.snd.fst, 0))
  map_add' x y := by
    apply space_ext <;> simp [mul_add]
  map_smul' a x := by
    apply space_ext <;> simp [mul_left_comm half a]

private lemma covariance_apply (x : Space) :
    covariance x = toLp 2 (half • x.fst, toLp 2 (x.snd.fst, 0)) := rfl

private noncomputable def conjugation (x : Space) : Space :=
  toLp 2 (star x.fst, toLp 2 (star x.snd.snd, star x.snd.fst))

private lemma covariance_form (x : Space) :
    (⟪x, covariance x⟫_ℂ).re = (1 / 2 : ℝ) * ‖x.fst‖ ^ 2 + ‖x.snd.fst‖ ^ 2 := by
  have h₁ : (⟪x.fst, x.fst⟫_ℂ).re = ‖x.fst‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) x.fst
  have h₂ : (⟪x.snd.fst, x.snd.fst⟫_ℂ).re = ‖x.snd.fst‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [covariance_apply, prod_inner_apply, ofLp_fst, ofLp_snd,
    inner_zero_right, add_zero, inner_smul_right, Complex.add_re, Complex.mul_re, half,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h₁, h₂]

private lemma covariance_half_eigenvectors (x : Space) :
    covariance x = half • x ↔ ∃ z : ℂ, x = line z := by
  constructor
  · intro hx
    have h₁ : x.snd.fst = half • x.snd.fst := congrArg (fun y : Space => y.snd.fst) hx
    have h₂ : 0 = half • x.snd.snd := congrArg (fun y : Space => y.snd.snd) hx
    have hu : x.snd.fst = 0 := (smul_eq_zero_iff_right half_ne_zero).mp <| by
      rw [← sub_half_smul x.snd.fst, sub_eq_zero]
      exact h₁
    have hv : x.snd.snd = 0 := (smul_eq_zero_iff_right half_ne_zero).mp h₂.symm
    exact ⟨x.fst, space_ext rfl hu hv⟩
  · rintro ⟨z, rfl⟩
    apply space_ext <;> simp [covariance_apply, line]

private lemma smul_line (a z : ℂ) : a • line z = line (a * z) := by
  apply space_ext <;> simp [line, smul_eq_mul]

private lemma line_one_ne_zero : line 1 ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun x : Space => x.fst) h)

private lemma covariance_not_paired :
    ¬ ∃ (B : Modes →ₗ[ℂ] Modes) (W : (Modes × Modes) ≃ₗ[ℂ] Space),
      ∀ p : Modes × Modes, covariance (W p) = W (B p.1, p.2 - B p.2) := by
  rintro ⟨B, W, hW⟩
  have transport (p : Modes × Modes) :
      covariance (W p) = half • W p ↔ (B p.1, p.2 - B p.2) = half • p := by
    rw [hW, ← map_smul W]
    exact W.injective.eq_iff
  let p := W.symm (line 1)
  have hp' : W p = line 1 := W.apply_symm_apply _
  have hp₀ : p ≠ 0 := by
    intro hp
    apply line_one_ne_zero
    rw [← hp', hp, map_zero]
  have hp : (B p.1, p.2 - B p.2) = half • p :=
    (transport p).mp ((covariance_half_eigenvectors (W p)).mpr ⟨1, hp'⟩)
  have hb₁ : B p.1 = half • p.1 := congrArg Prod.fst hp
  have h₂ : p.2 - B p.2 = half • p.2 := congrArg Prod.snd hp
  have hb₂ : B p.2 = half • p.2 := by
    calc
      B p.2 = p.2 - (p.2 - B p.2) := (sub_sub_cancel _ _).symm
      _ = half • p.2 := h₂ ▸ sub_half_smul p.2
  obtain ⟨v, hv, hBv⟩ : ∃ v : Modes, v ≠ 0 ∧ B v = half • v := by
    by_cases h : p.1 = 0
    · exact ⟨p.2, fun h' => hp₀ (Prod.ext h h'), hb₂⟩
    · exact ⟨p.1, h, hb₁⟩
  -- The paired form would put a copy of the same eigenvector in each summand.
  obtain ⟨z₁, hz₁⟩ := (covariance_half_eigenvectors (W (v, 0))).mp <|
    (transport (v, 0)).mpr (by simp [hBv, Prod.smul_mk])
  obtain ⟨z₂, hz₂⟩ := (covariance_half_eigenvectors (W (0, v))).mp <|
    (transport (0, v)).mpr (by simp [hBv, Prod.smul_mk, sub_half_smul])
  have hz₁₀ : z₁ ≠ 0 := by
    intro hz
    have heq : W (v, 0) = W 0 := by
      rw [hz₁, hz, map_zero]
      rfl
    exact hv (congrArg Prod.fst (W.injective heq))
  have hmul : z₂ • W (v, 0) = z₁ • W (0, v) := by
    rw [hz₁, hz₂, smul_line, smul_line, mul_comm z₂]
  rw [← map_smul W, ← map_smul W] at hmul
  have hzv : (0 : Modes) = z₁ • v := by
    simpa [Prod.smul_mk] using congrArg Prod.snd (W.injective hmul)
  exact hv ((smul_eq_zero_iff_right hz₁₀).mp hzv.symm)

theorem OMA.solution : type_of% @OMA.S_mo_364720.main := by
  refine ⟨covariance, conjugation, ?_, ?_, ?_, ?_, ?_, covariance_half_eigenvectors,
    covariance_not_paired⟩
  · intro x
    constructor
    · apply space_ext <;> simp [conjugation]
    · simp [conjugation, prod_norm_eq_of_L2, add_comm]
  · intro a b x y
    apply space_ext <;> simp [conjugation, star_add, star_smul]
  · intro x
    apply space_ext
    · simpa [conjugation, covariance_apply, star_smul, star_half] using (sub_half_smul x.fst).symm
    · simp [conjugation, covariance_apply]
    · simp [conjugation, covariance_apply]
  · intro x y
    simp only [covariance_apply, prod_inner_apply, ofLp_fst, ofLp_snd,
      inner_zero_left, inner_zero_right, add_zero, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_half]
  · intro x
    rw [covariance_form]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2 x.snd]
      nlinarith [sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.snd‖]
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [covariance_apply, prod_norm_sq_eq_of_L2, norm_half]
      nlinarith [sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.snd‖]
