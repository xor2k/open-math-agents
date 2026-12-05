import OMAStatements.S_mo_415569
open OMA.S_mo_415569
open Matrix
open scoped MatrixOrder

namespace Mo415569

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

lemma cof_mul (A B : Mat) : cof (A * B) = cof A * cof B := by
  simp [cof, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]

lemma cof_star (A : Mat) : cof Aᴴ = (cof A)ᴴ := by
  simp [cof, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjugate_transpose]

lemma cof_id : cof (1 : Mat) = 1 := by simp [cof]

lemma cof_unit {A : Mat} (h : IsUnit A) : IsUnit (cof A) := by
  have hh : cof A * cof A⁻¹ = 1 := by
    rw [← cof_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp h), cof_id]
  exact (IsUnit.mul_iff.mp (hh ▸ isUnit_one)).1

lemma sqrt_unit {Y : Mat} (hY : 0 ≤ Y) (uY : IsUnit Y) : IsUnit (CFC.sqrt Y) := by
  have hu : IsUnit (CFC.sqrt Y * CFC.sqrt Y) := by
    rwa [CFC.sqrt_mul_sqrt_self Y hY]
  exact (IsUnit.mul_iff.mp hu).1

lemma geom_diag (T : Mat) (hT : IsUnit T) (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    geomMean (T * diagonal x * Tᴴ) (T * Tᴴ) =
      T * diagonal (fun i => Real.sqrt (x i)) * Tᴴ := by
  let Y : Mat := T * Tᴴ
  have hy : 0 ≤ Y := Matrix.nonneg_iff_posSemidef.mpr (by
    simpa [Y] using (Matrix.PosSemidef.one : (1 : Mat).PosSemidef).mul_mul_conjTranspose_same T)
  have ht' : IsUnit Tᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det T).mp hT
  let R : Mat := CFC.sqrt Y
  have hr : R * R = Y := CFC.sqrt_mul_sqrt_self Y hy
  have hrh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hru : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp (sqrt_unit hy (hT.mul ht'))
  have hri := Matrix.mul_nonsing_inv R hru
  have hir := Matrix.nonsing_inv_mul R hru
  let W : Mat := R⁻¹ * T
  have hwh : Wᴴ = Tᴴ * R⁻¹ := by
    change (R⁻¹ * T)ᴴ = _
    rw [Matrix.conjTranspose_mul, hrh.inv.eq]
  have hw : W * Wᴴ = 1 := by
    rw [hwh]
    calc
      W * (Tᴴ * R⁻¹) = R⁻¹ * Y * R⁻¹ := by simp [W, Y, mul_assoc]
      _ = 1 := by rw [← hr, ← mul_assoc R⁻¹ R R, hir, one_mul, hri]
  have hw' : Wᴴ * W = 1 := mul_eq_one_comm.mp hw
  let D : Mat := diagonal (fun i => Real.sqrt (x i))
  have hd : D * D = diagonal x := by
    change diagonal (fun i => Real.sqrt (x i)) * diagonal (fun i => Real.sqrt (x i)) = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simpa [pow_two] using Real.sq_sqrt (hx i)
  have hsq : CFC.sqrt (R⁻¹ * (T * diagonal x * Tᴴ) * R⁻¹) = W * D * Wᴴ := by
    apply CFC.sqrt_unique
    · calc
        W * D * Wᴴ * (W * D * Wᴴ) = W * (D * (Wᴴ * W) * D) * Wᴴ := by simp [mul_assoc]
        _ = W * diagonal x * Wᴴ := by rw [hw', mul_one, hd]
        _ = _ := by rw [hwh]; simp only [W, mul_assoc]
    · exact Matrix.nonneg_iff_posSemidef.mpr
        ((Matrix.posSemidef_diagonal_iff.mpr (fun i => Real.sqrt_nonneg (x i))).mul_mul_conjTranspose_same W)
  have hRW : R * W = T := by simp [W, ← mul_assoc, hri]
  have hWR : Wᴴ * R = Tᴴ := by rw [hwh, mul_assoc, hir, mul_one]
  change R * CFC.sqrt (R⁻¹ * (T * diagonal x * Tᴴ) * R⁻¹) * R = _
  rw [hsq]
  calc
    R * (W * D * Wᴴ) * R = (R * W) * D * (Wᴴ * R) := by simp [mul_assoc]
    _ = _ := by rw [hRW, hWR]

lemma pair_prod (v : Fin 3 → ℝ) (i : Fin 3) :
    (∏ j ∈ Finset.univ.erase i, v j) = v (i + 1) * v (i + 2) := by
  have he : (Finset.univ : Finset (Fin 3)).erase i = Finset.univ.filter (fun j => j ≠ i) := by
    ext j
    simp
  rw [he, Finset.prod_filter, Fin.prod_univ_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases i
  · change (if (0 : Fin 3) ≠ 0 then v 0 else 1) *
      (if (1 : Fin 3) ≠ 0 then v 1 else 1) *
      (if (2 : Fin 3) ≠ 0 then v 2 else 1) = v 1 * v 2
    simp [Ne.symm h01, Ne.symm h02]
  · change (if (0 : Fin 3) ≠ 1 then v 0 else 1) *
      (if (1 : Fin 3) ≠ 1 then v 1 else 1) *
      (if (2 : Fin 3) ≠ 1 then v 2 else 1) = v 2 * v 0
    simp [h01, Ne.symm h12, mul_comm]
  · change (if (0 : Fin 3) ≠ 2 then v 0 else 1) *
      (if (1 : Fin 3) ≠ 2 then v 1 else 1) *
      (if (2 : Fin 3) ≠ 2 then v 2 else 1) = v 0 * v 1
    simp [h02, h12]

lemma cof_diag (a : Fin 3 → ℝ) : cof (diagonal a) =
    diagonal (fun i => a (i + 1) * a (i + 2)) := by
  simp only [cof, Matrix.adjugate_diagonal, Matrix.diagonal_transpose, pair_prod]

lemma polar_diag (a : Fin 3 → ℝ) : cofPolar (diagonal a) 1 =
    diagonal (fun i => (a (i + 1) + a (i + 2)) / 2) := by
  have h : (1 : Mat) = diagonal (fun _ => (1 : ℝ)) := by simp
  unfold cofPolar
  rw [h, Matrix.diagonal_add, cof_diag, cof_diag, cof_diag, Matrix.diagonal_sub,
    Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma polar_congr (M A B : Mat) :
    cofPolar (M * A * Mᴴ) (M * B * Mᴴ) =
      cof M * cofPolar A B * (cof M)ᴴ := by
  have h : M * A * Mᴴ + M * B * Mᴴ = M * (A + B) * Mᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul]
  simp only [cofPolar, h, cof_mul, cof_star, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul]

end Mo415569

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_415569.main := by
  open Mo415569 in
  intro A B hA hB
  let R : Mat := CFC.sqrt B
  have hb : 0 ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef
  have hr : R * R = B := CFC.sqrt_mul_sqrt_self B hb
  have hh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hu : IsUnit R := sqrt_unit hb hB.isUnit
  have hi := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hu)
  let N : Mat := R⁻¹ * A * R⁻¹
  have hn : N.PosSemidef := by
    simpa only [hh.inv.eq] using hA.posSemidef.mul_mul_conjTranspose_same R⁻¹
  let U := hn.isHermitian.eigenvectorUnitary
  let V : Mat := U
  let a := hn.isHermitian.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hn.eigenvalues_nonneg
  have hv : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  have hvs : IsUnit V := (IsUnit.mul_iff.mp (show IsUnit (V * Vᴴ) by rw [hv]; exact isUnit_one)).1
  have hN : N = V * diagonal a * Vᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] using hn.isHermitian.spectral_theorem
  let M : Mat := R * V
  have hm : IsUnit M := hu.mul hvs
  have hMh : Mᴴ = Vᴴ * R := by
    change (R * V)ᴴ = _
    rw [Matrix.conjTranspose_mul, hh.eq]
  have hAD : A = M * diagonal a * Mᴴ := by
    calc
      A = (R * R⁻¹) * A * (R⁻¹ * R) := by
        rw [hi, Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hu),
          one_mul, mul_one]
      _ = R * N * R := by simp only [N, mul_assoc]
      _ = _ := by rw [hN, hMh]; simp [M, mul_assoc]
  have hBD : B = M * 1 * Mᴴ := by
    rw [mul_one, hMh]
    calc
      B = R * (V * Vᴴ) * R := by rw [hv, mul_one, hr]
      _ = _ := by simp [M, mul_assoc]
  have hcofA : cof A = cof M * diagonal (fun i => a (i + 1) * a (i + 2)) * (cof M)ᴴ := by
    rw [hAD, cof_mul (M * diagonal a) Mᴴ, cof_mul M (diagonal a), cof_star, cof_diag]
  have hcofB : cof B = cof M * (cof M)ᴴ := by
    rw [hBD, mul_one, cof_mul M Mᴴ, cof_star]
  have hp : cofPolar A B =
      cof M * diagonal (fun i => (a (i + 1) + a (i + 2)) / 2) * (cof M)ᴴ := by
    rw [hAD, hBD, polar_congr M (diagonal a) 1, polar_diag]
  rw [hcofA, hcofB, hp]
  rw [geom_diag _ (cof_unit hm) _ (fun i => mul_nonneg (ha _) (ha _))]
  apply Matrix.le_iff.mpr
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  apply sub_nonneg.mpr
  apply (Real.sqrt_le_iff).mpr
  constructor
  · exact div_nonneg (add_nonneg (ha _) (ha _)) (by norm_num)
  · nlinarith [sq_nonneg (a (i + 1) - a (i + 2))]
