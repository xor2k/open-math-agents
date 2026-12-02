import OMAStatements.S_mo_122594

open Matrix NormedSpace OMA.S_mo_122594
open scoped Matrix Matrix.Norms.Operator

namespace OMA.P_mo_122594

-- adapted from `OMA.exp450_mul` in proofs/mo-450692.lean
private theorem exp_smul_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (a b : ℝ) : exp (a • X) * exp (b • X) = exp ((a + b) • X) := by
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl X).smul_left a).smul_right b

private theorem exp_mul_exp_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) : exp X * exp (-X) = 1 := by
  simpa using exp_smul_add X 1 (-1)

private theorem exp_skew_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) : exp X ∈ orthogonalGroup ι ℝ := by
  rw [mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hX, exp_mul_exp_neg]

private theorem exp_skew_special {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) : exp X ∈ specialOrthogonalGroup ι ℝ := by
  rw [mem_specialOrthogonalGroup_iff]
  refine ⟨exp_skew_orthogonal hX, ?_⟩
  let Y : Matrix ι ι ℝ := (1 / 2 : ℝ) • X
  have hY : Yᵀ = -Y := by simp [Y, Matrix.transpose_smul, hX, smul_neg]
  have hYorth := (mem_orthogonalGroup_iff ι ℝ).mp (exp_skew_orthogonal hY)
  have hdet := congrArg Matrix.det hYorth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have hhalf : exp Y * exp Y = exp X := by
    dsimp [Y]
    rw [exp_smul_add]
    norm_num
  rw [← hhalf, Matrix.det_mul]
  exact hdet

private theorem generated_mem_special {n : ℕ} : H n ≤ specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨X, hX, rfl⟩
  exact exp_skew_special hX.1

/-- On the plane spanned by `e` and `u`, the exponential of the generator is a rotation. -/
private theorem exp_plane_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (e u : ι → ℝ) (he : A *ᵥ e = u) (hu : A *ᵥ u = -e)
    (t : ℝ) : exp (t • A) *ᵥ e = Real.cos t • e + Real.sin t • u := by
  have hEven : ∀ j : ℕ, (A ^ 2) ^ j *ᵥ e = ((-1 : ℝ) ^ j) • e := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, pow_two, ← mulVec_mulVec, he, hu,
        smul_neg, pow_succ, mul_neg_one, neg_smul]
  have hOdd (j : ℕ) : A ^ (2 * j + 1) *ᵥ e = ((-1 : ℝ) ^ j) • u := by
    rw [pow_succ', ← mulVec_mulVec, pow_mul, hEven, mulVec_smul, he]
  let L : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    (Matrix.mulVecBilin ℝ ℝ).flip e |>.toContinuousLinearMap
  have hSeries := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  change HasSum (fun j : ℕ => ((Nat.factorial j : ℝ)⁻¹ • (t • A) ^ j) *ᵥ e)
    (exp (t • A) *ᵥ e) at hSeries
  apply hSeries.unique
  apply HasSum.even_add_odd
  · convert (Real.hasSum_cos t).smul_const e using 1
    funext j
    rw [smul_pow, smul_mulVec, smul_mulVec, pow_mul A, hEven, smul_smul, smul_smul]
    congr 1
    ring
  · convert (Real.hasSum_sin t).smul_const u using 1
    funext j
    rw [smul_pow, smul_mulVec, smul_mulVec, hOdd, smul_smul, smul_smul]
    congr 1
    ring

private theorem rotation_to_column (n : ℕ) (v : Fin (n + 2) → ℝ)
    (hv : v ⬝ᵥ v = 1) :
    ∃ X ∈ hSet (n + 1), exp X *ᵥ Pi.single (Fin.last (n + 1)) 1 = v := by
  let last := Fin.last (n + 1)
  let e : Fin (n + 2) → ℝ := Pi.single last 1
  let c := v last
  let w := v - c • e
  have he : e last = 1 := Pi.single_eq_same _ _
  have hwl : w last = 0 := by simp [w, c, he]
  have hw : w ⬝ᵥ w = 1 - c ^ 2 := by
    simp [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, e,
      dotProduct_single, single_dotProduct, hv, c]
    ring
  have hwn : 0 ≤ w ⬝ᵥ w := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hc₁ : -1 ≤ c := by nlinarith
  have hc₂ : c ≤ 1 := by nlinarith
  let s := Real.sqrt (1 - c ^ 2)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (hw ▸ hwn)
  have hvc : c • e + w = v := by
    change c • e + (v - c • e) = v
    abel
  have get_rotation (u : Fin (n + 2) → ℝ) (hul : u last = 0) (hu : u ⬝ᵥ u = 1)
      (hsu : s • u = w) :
      ∃ X ∈ hSet (n + 1), exp X *ᵥ e = v := by
    let A := vecMulVec u e - vecMulVec e u
    let t := Real.arccos c
    have hAe : A *ᵥ e = u := by
      rw [show A = vecMulVec u e - vecMulVec e u from rfl, sub_mulVec,
        vecMulVec_mulVec, vecMulVec_mulVec]
      simp [e, dotProduct_single, hul]
    have hAu : A *ᵥ u = -e := by
      simp [A, sub_mulVec, vecMulVec_mulVec, e, single_dotProduct, hul, hu]
    refine ⟨t • A, ⟨?_, ?_⟩, ?_⟩
    · change (t • A)ᵀ = -(t • A)
      rw [Matrix.transpose_smul, ← smul_neg]
      congr 1
      simp [A, Matrix.transpose_sub, Matrix.transpose_vecMulVec]
    · intro i j hi hj
      have hei : e i = 0 := Pi.single_eq_of_ne hi _
      have hej : e j = 0 := Pi.single_eq_of_ne hj _
      simp [A, Matrix.vecMulVec_apply, hei, hej]
    · rw [exp_plane_apply A e u hAe hAu]
      change Real.cos (Real.arccos c) • e + Real.sin (Real.arccos c) • u = v
      rw [Real.cos_arccos hc₁ hc₂, Real.sin_arccos]
      change c • e + s • u = v
      rw [hsu, hvc]
  -- At either pole any unit vector perpendicular to the last axis determines a rotation plane.
  by_cases hs : s = 0
  · have hw0 : w = 0 := by
      apply dotProduct_self_eq_zero.mp
      rw [hw, ← hs_sq, hs]
      norm_num
    let u : Fin (n + 2) → ℝ := Pi.single 0 1
    have hl : last ≠ 0 := by
      intro h
      have hh := congrArg Fin.val h
      simp [last] at hh
    exact get_rotation u (by simp [u, Pi.single_eq_of_ne hl])
      (by simp [u, dotProduct_single]) (by simp [hs, hw0])
  · let u := s⁻¹ • w
    apply get_rotation u
    · simp [u, hwl]
    · change (s⁻¹ • w) ⬝ᵥ (s⁻¹ • w) = 1
      rw [smul_dotProduct, dotProduct_smul, hw, ← hs_sq, smul_eq_mul, smul_eq_mul]
      field_simp
    · simp [u, smul_smul, hs]

end OMA.P_mo_122594

open OMA.P_mo_122594

theorem OMA.solution : type_of% @OMA.S_mo_122594.main := by
  intro n k
  constructor
  · intro hk
    cases n with
    | zero =>
      have hdet := (mem_specialOrthogonalGroup_iff.mp hk).2
      have hk0 : k 0 0 = 1 := (Matrix.det_fin_one k).symm.trans hdet
      have hk1 : k = 1 := by
        ext i j
        fin_cases i
        fin_cases j
        simpa using hk0
      refine ⟨1, (H 0).one_mem, k, ⟨hk, ?_⟩, (one_mul k).symm⟩
      rw [hk1, one_mulVec]
    | succ n =>
      let e : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) 1
      let v := k.col (Fin.last (n + 1))
      have hkorth := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp hk).1
      have hv : v ⬝ᵥ v = 1 := by
        have h := congrArg (fun A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ =>
          A (Fin.last (n + 1)) (Fin.last (n + 1))) hkorth
        simpa [v, Matrix.col, Matrix.mul_apply, dotProduct] using h
      obtain ⟨X, hX, hXe⟩ := rotation_to_column n v hv
      have hke : k *ᵥ e = v := by
        simp [e, v]
      have hXneg : (-X)ᵀ = -(-X) := by rw [Matrix.transpose_neg, hX.1]
      have hi' : exp (-X) * exp X = 1 := by simpa using exp_mul_exp_neg (-X)
      refine ⟨exp X, Submonoid.subset_closure ⟨X, hX, rfl⟩, exp (-X) * k,
        ⟨(specialOrthogonalGroup _ ℝ).mul_mem (exp_skew_special hXneg) hk, ?_⟩, ?_⟩
      · change (exp (-X) * k) *ᵥ e = e
        rw [← mulVec_mulVec, hke, ← hXe, mulVec_mulVec, hi', one_mulVec]
      · rw [← Matrix.mul_assoc, exp_mul_exp_neg, one_mul]
  · rintro ⟨h, hh, m, hm, rfl⟩
    exact (specialOrthogonalGroup _ ℝ).mul_mem (generated_mem_special hh) hm.1
