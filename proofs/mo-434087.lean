import OMAStatements.S_mo_434087

open OMA.S_mo_434087
open Matrix
open MeasureTheory

private noncomputable def moMatrix {d : ℕ} (l : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ).updateCol l (fun _ => 1 / 2)

private lemma moDet {d : ℕ} (l : Fin d) : (moMatrix l).det = 1 / 2 := by
  classical
  have he (k : Fin d) : (∑ i : Fin d, (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) k i) = 1 / 2 := by
    simp [Matrix.one_apply]
  have h := Matrix.det_updateCol_sum (1 : Matrix (Fin d) (Fin d) ℝ) l (fun _ => (1 / 2 : ℝ))
  change ((1 : Matrix (Fin d) (Fin d) ℝ).updateCol l (fun k => ∑ i, (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) k i)).det = _ at h
  rw [funext he] at h
  simpa only [moMatrix, Matrix.det_one, smul_eq_mul, mul_one] using h

private lemma moMulVec {d : ℕ} (l : Fin d) (x : Fin d → ℝ) (i : Fin d) :
    (moMatrix l).mulVec x i = (if i = l then 0 else x i) + x l / 2 := by
  classical
  have hM : moMatrix l = 1 + Matrix.vecMulVec
      (fun j => (1 / 2 : ℝ) - (1 : Matrix (Fin d) (Fin d) ℝ) j l) (Pi.single l 1) := by
    ext j k
    by_cases h : k = l
    · subst k
      simp [moMatrix, Matrix.vecMulVec_apply]
    · simp [moMatrix, Matrix.vecMulVec_apply, h]
  rw [hM, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  have hx : Pi.single l (1 : ℝ) ⬝ᵥ x = x l := by
    simp [dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  rw [hx]
  change x i + ((1 / 2 : ℝ) - (1 : Matrix (Fin d) (Fin d) ℝ) i l) * x l = _
  by_cases h : i = l
  · subst i
    simp
    ring
  · simp [h]
    ring

private def moLift {d : ℕ} (l j : Fin d) : Fin d → ℤ :=
  if j = l then fun i => if i = l then 2 else -1 else Pi.single j 1

private lemma moLift_mul {d : ℕ} (l j : Fin d) :
    (moMatrix l).mulVec (fun i => (moLift l j i : ℝ)) = Pi.single j 1 := by
  funext i
  rw [moMulVec]
  by_cases hj : j = l
  · subst j
    by_cases hi : i = l <;> simp [moLift, hi]
  · have hl : l ≠ j := Ne.symm hj
    by_cases hi : i = l <;> simp [moLift, Pi.single_apply, hj, hl, hi]

private lemma moHalf (m : ℤ) : (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
  by_cases hm : 0 ≤ m
  · have h : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [sq_nonneg (m : ℝ)]
  · have hm' : m ≤ -1 := by omega
    have h : (m : ℝ) ≤ -1 := by exact_mod_cast hm'
    nlinarith [sq_nonneg ((m : ℝ) + 1)]

private lemma moOdd {d : ℕ} (hd : 5 ≤ d) (l : Fin d) (z : Fin d → ℤ)
    (hz : ¬ (2 : ℤ) ∣ z l) :
    (11 / 10 : ℝ) ≤ ‖WithLp.toLp 2 ((moMatrix l).mulVec fun i => (z i : ℝ))‖ := by
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((moMatrix l).mulVec fun i => (z i : ℝ))
  have hz' : z l = 2 * (z l / 2) + 1 := by omega
  have hc : (z l : ℝ) = 2 * ((z l / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hz'
  have hcoord (i : Fin d) : (1 / 4 : ℝ) ≤ ‖x.ofLp i‖ ^ 2 := by
    change (1 / 4 : ℝ) ≤ ‖(moMatrix l).mulVec (fun j => (z j : ℝ)) i‖ ^ 2
    rw [moMulVec, Real.norm_eq_abs, sq_abs, hc]
    by_cases hi : i = l
    · simp only [hi, if_true, zero_add]
      convert moHalf (z l / 2) using 1
      ring
    · simp only [hi, if_false]
      convert moHalf (z i + z l / 2) using 1
      push_cast
      ring
  have hsum : (d : ℝ) * (1 / 4) ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hcoord i)
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  change _ ≤ ‖x‖
  by_contra! h
  nlinarith [norm_nonneg x]

private noncomputable def moCol {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A.col j)

private lemma moNormBounds {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, ‖moCol (A - c • 1) j‖ < c / (100 * (d : ℝ)))
    (x : Fin d → ℝ) :
    c * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ -
        c / 100 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖
      ≤ ‖(WithLp.toLp 2 (A.mulVec x) : EuclideanSpace ℝ (Fin d))‖ ∧
    ‖(WithLp.toLp 2 (A.mulVec x) : EuclideanSpace ℝ (Fin d))‖
      ≤ c * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ +
        c / 100 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  let X : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  let Y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (A.mulVec x)
  let B := A - c • 1
  have hB : Y - c • X = ∑ j : Fin d, x j • moCol B j := by
    have H : (WithLp.toLp 2 (B.mulVec x) : EuclideanSpace ℝ (Fin d)) = Y - c • X := by
      simp [B, X, Y, Matrix.sub_mulVec, Matrix.smul_mulVec, WithLp.toLp_smul, WithLp.toLp_sub]
    rw [← H]
    ext i
    change (B.mulVec x) i = _
    simp [Matrix.mulVec, dotProduct, moCol, mul_comm]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he : ‖Y - c • X‖ ≤ c / 100 * ‖X‖ := calc
    ‖Y - c • X‖ ≤ ∑ j : Fin d, ‖x j • moCol B j‖ := by
      rw [hB]
      exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, ‖X‖ * (c / (100 * (d : ℝ))) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le X j) (hA j).le (norm_nonneg _) (norm_nonneg X)
    _ = c / 100 * ‖X‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  have hnorm : ‖c • X‖ = c * ‖X‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have h₁ := (norm_sub_norm_le Y (c • X)).trans he
  have h₂ := norm_sub_norm_le (c • X) Y
  rw [norm_sub_rev] at h₂
  have h₃ := h₂.trans he
  rw [hnorm] at h₁ h₃
  change _ ≤ ‖Y‖ ∧ ‖Y‖ ≤ _
  constructor <;> linarith

private def moEven {d : ℕ} (l : Fin d) : Submodule ℤ (Fin d → ℤ) where
  carrier := {z | (2 : ℤ) ∣ z l}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact dvd_add hx hy
  smul_mem' := by
    intro c z hz
    change (2 : ℤ) ∣ c * z l
    exact dvd_mul_of_dvd_right hz c

private lemma moInj {d : ℕ} (g : Matrix.SpecialLinearGroup (Fin d) ℝ) :
    Function.Injective (latticeMap g) := by
  have hg : IsUnit g.1 := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [g.det_coe]; exact isUnit_one)
  intro x y h
  have hv := congrArg WithLp.ofLp h
  change g.1.mulVec (fun i => (x i : ℝ)) = g.1.mulVec (fun i => (y i : ℝ)) at hv
  have hxy := Matrix.mulVec_injective_of_isUnit hg hv
  funext i
  exact_mod_cast congrFun hxy i

private lemma moMatrix_unit {d : ℕ} (l : Fin d) : IsUnit (moMatrix l).det := by
  rw [moDet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma moBad {d : ℕ} (hd : 5 ≤ d) (l : Fin d) {c : ℝ} (hc : 0 < c)
    (g : Matrix.SpecialLinearGroup (Fin d) ℝ)
    (h : ∀ j, ‖moCol (g.1 * (moMatrix l)⁻¹ - c • 1) j‖ < c / (100 * (d : ℝ))) :
    g ∈ nonBasisMinimaSet d := by
  classical
  let A := g.1 * (moMatrix l)⁻¹
  have hAM : A * moMatrix l = g.1 := by
    simp [A, mul_assoc, Matrix.nonsing_inv_mul _ (moMatrix_unit l)]
  have hg : IsUnit g.1 := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [g.det_coe]; exact isUnit_one)
  have hInv : IsUnit ((moMatrix l)⁻¹) :=
    Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).2 (moMatrix_unit l))
  let T : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp A.mulVecLin
  have hT : Function.Injective T := by
    exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective.comp
      (Matrix.mulVec_injective_of_isUnit (hg.mul hInv))
  let w (j : Fin d) := T (Pi.single j 1)
  have hw (j : Fin d) : w j = latticeMap g (moLift l j) := by
    change WithLp.toLp 2 (A.mulVec (Pi.single j 1)) =
      WithLp.toLp 2 (g.1.mulVec fun i => (moLift l j i : ℝ))
    rw [← moLift_mul l j, Matrix.mulVec_mulVec, hAM]
  have hwmem (j : Fin d) : w j ∈ latticeOf g := ⟨moLift l j, (hw j).symm⟩
  have hwlin : LinearIndependent ℝ w := by
    simpa only [w, Function.comp_def, Pi.basisFun_apply] using
      (Pi.basisFun ℝ (Fin d)).linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hT)
  have hnorm (j : Fin d) : ‖w j‖ ≤ 101 / 100 * c := by
    have hu : ‖(WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      change ‖PiLp.single 2 (β := fun _ : Fin d => ℝ) j (1 : ℝ)‖ = 1
      rw [PiLp.norm_single, norm_one]
    have hb := (moNormBounds (by omega) hc A h (Pi.single j 1)).2
    rw [hu] at hb
    change ‖w j‖ ≤ _ at hb
    linarith
  have hmin (i : Fin d) : successiveMinimum g (i.val + 1) ≤ 101 / 100 * c := by
    unfold successiveMinimum
    apply csInf_le
    · exact ⟨0, fun r hr => hr.1⟩
    · let f : Fin (i.val + 1) → Fin d := Fin.castLE (by omega)
      exact ⟨by linarith, w ∘ f, fun j => hwmem (f j),
        hwlin.comp f (Fin.castLE_injective _), fun j => hnorm (f j)⟩
  have hlong (z : Fin d → ℤ) (hz : ¬ (2 : ℤ) ∣ z l) :
      101 / 100 * c < ‖latticeMap g z‖ := by
    let x := (moMatrix l).mulVec (fun i => (z i : ℝ))
    have hx : (11 / 10 : ℝ) ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ :=
      moOdd hd l z hz
    have hb := (moNormBounds (by omega) hc A h x).1
    have he : (WithLp.toLp 2 (A.mulVec x) : EuclideanSpace ℝ (Fin d)) = latticeMap g z := by
      change WithLp.toLp 2 (A.mulVec ((moMatrix l).mulVec fun i => (z i : ℝ))) =
        WithLp.toLp 2 (g.1.mulVec fun i => (z i : ℝ))
      rw [Matrix.mulVec_mulVec, hAM]
    rw [he] at hb
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hx)]
  rintro ⟨v, _, hspan, hv⟩
  let E := (moEven l).map (latticeMap g)
  have hvE : Submodule.span ℤ (Set.range v) ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm : v i ∈ latticeOf g := hspan ▸ Submodule.subset_span (Set.mem_range_self i)
    rcases hm with ⟨z, rfl_eq⟩
    have hz : (2 : ℤ) ∣ z l := by
      by_contra hn
      have hh := hlong z hn
      rw [rfl_eq, hv i] at hh
      exact (not_lt_of_ge (hmin i)) hh
    exact ⟨z, hz, rfl_eq⟩
  let u : Fin d → ℤ := Pi.single l 1
  have hu : latticeMap g u ∈ latticeOf g := ⟨u, rfl⟩
  have he : latticeMap g u ∈ E := hvE (hspan.symm ▸ hu)
  rcases he with ⟨z, hz, heq⟩
  have hzu : z = u := moInj g heq
  change (2 : ℤ) ∣ z l at hz
  rw [hzu] at hz
  simp [u] at hz

theorem OMA.solution : type_of% @OMA.S_mo_434087.main := by
  intro d hd
  classical
  let l : Fin d := ⟨0, by omega⟩
  let c : ℝ := (2 : ℝ) ^ (1 / (d : ℝ))
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hpow : c ^ d = 2 := by
    change ((2 : ℝ) ^ (1 / (d : ℝ))) ^ d = 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [div_mul_cancel₀ _ hdR.ne', Real.rpow_one]
  let g₀ : Matrix.SpecialLinearGroup (Fin d) ℝ := ⟨c • moMatrix l, by
    rw [Matrix.det_smul, Fintype.card_fin, hpow, moDet]
    norm_num⟩
  let U : Set (Matrix.SpecialLinearGroup (Fin d) ℝ) :=
    ⋂ j : Fin d, {g | ‖moCol (g.1 * (moMatrix l)⁻¹ - c • 1) j‖ < c / (100 * (d : ℝ))}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_lt _ continuous_const
    have hm : Continuous (fun g : Matrix.SpecialLinearGroup (Fin d) ℝ =>
        g.1 * (moMatrix l)⁻¹ - c • 1) :=
      (continuous_subtype_val.matrix_mul continuous_const).sub continuous_const
    apply Continuous.norm
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    exact continuous_pi fun i => (continuous_apply j).comp ((continuous_apply i).comp hm)
  have hg₀ : g₀ ∈ U := by
    apply Set.mem_iInter.mpr
    intro j
    have he : g₀.1 * (moMatrix l)⁻¹ = c • 1 := by
      change (c • moMatrix l) * (moMatrix l)⁻¹ = c • 1
      rw [smul_mul_assoc, Matrix.mul_nonsing_inv _ (moMatrix_unit l)]
    change ‖moCol (g₀.1 * (moMatrix l)⁻¹ - c • 1) j‖ < c / (100 * (d : ℝ))
    rw [he, sub_self]
    have hz : moCol (0 : Matrix (Fin d) (Fin d) ℝ) j = 0 := rfl
    rw [hz, norm_zero]
    positivity
  have hsub : U ⊆ nonBasisMinimaSet d := by
    intro g hg
    apply moBad hd l hc g
    simpa only [U, Set.mem_iInter, Set.mem_ofPred_eq] using hg
  refine ⟨⟨g₀, interior_maximal hsub hU hg₀⟩, ?_⟩
  intro m μ hμ
  exact (hU.measure_pos μ ⟨g₀, hg₀⟩).trans_le (measure_mono hsub)
