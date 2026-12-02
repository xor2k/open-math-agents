import OMAStatements.S_mo_126421

namespace OMA.P_mo_126421

open Matrix OMA.S_mo_126421

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

private theorem skew (X : so 4) : (X : Mat4)ᵀ = -(X : Mat4) :=
  (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ (X : Mat4)).mp X.property

private theorem skew_entry (X : so 4) (i j : Fin 4) :
    (X : Mat4) j i = -(X : Mat4) i j :=
  congrArg (fun A : Mat4 => A i j) (skew X)

private theorem diagonal_zero (X : so 4) (i : Fin 4) : (X : Mat4) i i = 0 := by
  linarith [skew_entry X i i]

private def pairing (X : so 4) (u v : Fin 4 → ℝ) : ℝ :=
  (u ᵥ* (X : Mat4)) ⬝ᵥ v

private theorem pairing_skew (X : so 4) (u v : Fin 4 → ℝ) :
    pairing X v u = -pairing X u v := by
  unfold pairing
  rw [← dotProduct_vecMul_transpose, skew, vecMul_neg, neg_dotProduct]

private theorem pairing_self (X : so 4) (u : Fin 4 → ℝ) : pairing X u u = 0 := by
  linarith [pairing_skew X u u]

private def pfaffian (A : Mat4) : ℝ :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

/-- The Pfaffian of the matrix of pairings is alternating in the four vectors. -/
private def pfaffianRows (X : so 4) : (Fin 4 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ where
  toFun v := pfaffian (fun i j => pairing X (v i) (v j))
  map_update_add' v i x y := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [pfaffian, pairing, Function.update, Fin.ext_iff, add_vecMul, add_dotProduct, dotProduct_add] <;>
      ring
  map_update_smul' v i c x := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [pfaffian, pairing, Function.update, Fin.ext_iff, smul_vecMul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] <;>
      ring
  map_eq_zero_of_eq' v i j h hne := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> try contradiction
    all_goals
      simp only [pfaffian, h, pairing_self,
        pairing_skew X (v 0) (v 1), pairing_skew X (v 0) (v 2),
        pairing_skew X (v 1) (v 2), pairing_skew X (v 1) (v 3), pairing_skew X (v 2) (v 3)]
      ring

private theorem pfaffianRows_apply (X : so 4) (g : Mat4) :
    pfaffianRows X g = pfaffian (g * (X : Mat4) * gᵀ) := rfl

private theorem pfaffian_congr (X : so 4) (g : Mat4) :
    pfaffian (g * (X : Mat4) * gᵀ) = g.det * pfaffian (X : Mat4) := by
  let e := Pi.basisFun ℝ (Fin 4)
  have he (A : Fin 4 → Fin 4 → ℝ) : e.toMatrix A = (A : Mat4)ᵀ := by
    ext i j
    exact Pi.basisFun_repr ℝ (Fin 4) (A j) i
  have h (A : Fin 4 → Fin 4 → ℝ) : pfaffianRows X A = pfaffianRows X e * Matrix.det A := by
    calc
      pfaffianRows X A = (pfaffianRows X e • e.det) A :=
        DFunLike.congr_fun ((pfaffianRows X).eq_smul_basis_det e) A
      _ = _ := by
        rw [AlternatingMap.smul_apply, Module.Basis.det_apply, he, det_transpose A, smul_eq_mul]
  have h₁ : pfaffianRows X e = pfaffian (X : Mat4) := by
    calc
      pfaffianRows X e = pfaffianRows X (1 : Mat4) := by
        simpa only [det_one, mul_one] using (h (1 : Mat4)).symm
      _ = _ := by rw [pfaffianRows_apply, transpose_one, Matrix.one_mul, Matrix.mul_one]
  calc
    pfaffian (g * (X : Mat4) * gᵀ) = pfaffianRows X g := (pfaffianRows_apply X g).symm
    _ = pfaffianRows X e * g.det := h g
    _ = _ := by rw [h₁, mul_comm]

private def tracePairing (A C : Mat4) : ℝ :=
  A 0 1 * C 0 1 + A 0 2 * C 0 2 + A 0 3 * C 0 3 +
  A 1 2 * C 1 2 + A 1 3 * C 1 3 + A 2 3 * C 2 3

private theorem sum_fin4 (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = _
  ring

private theorem tracePairing_eq (X Y : so 4) :
    tracePairing (X : Mat4) (Y : Mat4) = -(1 / 2) * trace ((X : Mat4) * (Y : Mat4)) := by
  simp only [tracePairing, trace, diag, Matrix.mul_apply, sum_fin4, diagonal_zero,
    skew_entry X 0 1, skew_entry X 0 2, skew_entry X 0 3,
    skew_entry X 1 2, skew_entry X 1 3, skew_entry X 2 3,
    skew_entry Y 0 1, skew_entry Y 0 2, skew_entry Y 0 3,
    skew_entry Y 1 2, skew_entry Y 1 3, skew_entry Y 2 3]
  ring

/-- The symmetric bilinear form obtained by polarizing the Pfaffian. -/
private noncomputable def pfaffianPolar (A C : Mat4) : ℝ :=
  (A 0 1 * C 2 3 + C 0 1 * A 2 3 - (A 0 2 * C 1 3 + C 0 2 * A 1 3) +
    (A 0 3 * C 1 2 + C 0 3 * A 1 2)) / 2

private theorem pfaffianPolar_eq (A C : Mat4) :
    pfaffianPolar A C = (pfaffian (A + C) - pfaffian A - pfaffian C) / 2 := by
  simp only [pfaffianPolar, pfaffian, Matrix.add_apply]
  ring

private theorem coe_add (X Y : so 4) : ((X + Y : so 4) : Mat4) = (X : Mat4) + (Y : Mat4) := rfl

private theorem coe_smul (c : ℝ) (X : so 4) : ((c • X : so 4) : Mat4) = c • (X : Mat4) := rfl

private noncomputable def metric : LinearMap.BilinForm ℝ (so 4) :=
  LinearMap.mk₂ ℝ (fun X Y : so 4 => tracePairing X Y + pfaffianPolar X Y)
    (by intros; simp only [tracePairing, pfaffianPolar, coe_add, Matrix.add_apply]; ring)
    (by
      intros
      simp only [tracePairing, pfaffianPolar, coe_smul, Matrix.smul_apply, smul_eq_mul]
      ring)
    (by intros; simp only [tracePairing, pfaffianPolar, coe_add, Matrix.add_apply]; ring)
    (by
      intros
      simp only [tracePairing, pfaffianPolar, coe_smul, Matrix.smul_apply, smul_eq_mul]
      ring)

private theorem metric_apply (X Y : so 4) :
    metric X Y = tracePairing (X : Mat4) (Y : Mat4) + pfaffianPolar (X : Mat4) (Y : Mat4) := rfl

private theorem metric_pos (X : so 4) (hX : X ≠ 0) : 0 < metric X X := by
  let A : Mat4 := X
  by_contra! h
  rw [metric_apply] at h
  change tracePairing A A + pfaffianPolar A A ≤ 0 at h
  unfold tracePairing pfaffianPolar at h
  -- Twice the diagonal value is the sum of the six coordinate squares and three more squares.
  have hs : A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2 + A 1 2 ^ 2 + A 1 3 ^ 2 + A 2 3 ^ 2 ≤ 0 := by
    nlinarith only [h, sq_nonneg (A 0 1 + A 2 3), sq_nonneg (A 0 2 - A 1 3),
      sq_nonneg (A 0 3 + A 1 2)]
  have hz : A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 0 3 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧ A 2 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> by_contra! hn <;>
      nlinarith only [hs, sq_pos_of_ne_zero hn, sq_nonneg (A 0 1), sq_nonneg (A 0 2),
        sq_nonneg (A 0 3), sq_nonneg (A 1 2), sq_nonneg (A 1 3), sq_nonneg (A 2 3)]
  rcases hz with ⟨h01, h02, h03, h12, h13, h23⟩
  apply hX
  apply Subtype.ext
  ext i j
  change (X : Mat4) i j = 0
  dsimp only [A] at h01 h02 h03 h12 h13 h23
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [diagonal_zero, h01, h02, h03, h12, h13, h23, neg_zero,
      skew_entry X 0 1, skew_entry X 0 2, skew_entry X 0 3,
      skew_entry X 1 2, skew_entry X 1 3, skew_entry X 2 3]

private theorem trace_congr (g A C : Mat4) (hg : gᵀ * g = 1) :
    trace ((g * A * gᵀ) * (g * C * gᵀ)) = trace (A * C) := by
  have hp : (g * A * gᵀ) * (g * C * gᵀ) = g * (A * C) * gᵀ := by
    calc
      _ = g * (A * ((gᵀ * g) * (C * gᵀ))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [hp, trace_mul_cycle, hg, Matrix.one_mul]

private theorem metric_invariant : IsBiInvariantMetric 4 metric := by
  refine ⟨?_, metric_pos, ?_⟩
  · intro X Y
    simp only [metric_apply, tracePairing, pfaffianPolar]
    ring
  · intro g hg X Y X' Y' hX hY
    obtain ⟨horth, hdet⟩ := mem_specialOrthogonalGroup_iff.mp hg
    have hgg : gᵀ * g = 1 := (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp horth
    have hpf (U U' : so 4) (hU : (U' : Mat4) = g * (U : Mat4) * gᵀ) :
        pfaffian (U' : Mat4) = pfaffian (U : Mat4) := by
      rw [hU, pfaffian_congr, hdet, one_mul]
    have hXY : ((X' + Y' : so 4) : Mat4) = g * ((X + Y : so 4) : Mat4) * gᵀ := by
      simp only [coe_add, hX, hY, Matrix.mul_add, Matrix.add_mul]
    simp only [metric_apply, tracePairing_eq, pfaffianPolar_eq]
    rw [← coe_add, ← coe_add,
      hpf _ _ hXY, hpf _ _ hX, hpf _ _ hY, hX, hY, trace_congr _ _ _ hgg]

private def plane01 : so 4 :=
  ⟨!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], by
    apply (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [transpose_apply]⟩

private def plane23 : so 4 :=
  ⟨!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0], by
    apply (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [transpose_apply]⟩

private theorem no_scalar (c : ℝ) :
    metric plane01 plane23 ≠ c * (-(1 / 2) * trace ((plane01 : Mat4) * (plane23 : Mat4))) := by
  rw [← tracePairing_eq, metric_apply]
  norm_num [tracePairing, pfaffianPolar, plane01, plane23, cons_val_two, cons_val_three,
    vecHead, vecTail]

end OMA.P_mo_126421

/-- The Pfaffian gives an extra invariant quadratic form on the skew matrices of size four. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126421.main) := by
  intro h
  open OMA.P_mo_126421 in
  obtain ⟨c, hc⟩ := h 4 metric metric_invariant
  exact no_scalar c (hc plane01 plane23)
