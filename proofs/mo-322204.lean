import OMAStatements.S_mo_322204

open Matrix
open scoped MatrixOrder

/-- The positive square root of the Hessian gives a Hermitian representative of the
Jacobian, with the same characteristic polynomial. -/
private theorem exists_pos_spectrum_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H S : Matrix ι ι ℝ} (hH : H.PosDef) (hS : S.IsHermitian)
    (i : ι) (hi : 0 < S i i) :
    ∃ r ∈ spectrum ℝ (S * H), 0 < r := by
  let P := CFC.sqrt H
  have hP : P.IsHermitian := (CFC.sqrt_nonneg H).posSemidef.isHermitian
  have hPP : P * P = H := by
    simpa only [sq] using CFC.sq_sqrt H hH.posSemidef.nonneg
  have hPu : IsUnit P := isUnit_of_mul_isUnit_left (hPP.symm ▸ hH.isUnit)
  let K := P * S * P
  have hK : K.IsHermitian := by
    simpa only [hP.eq] using isHermitian_conjTranspose_mul_mul P hS
  have hchar : K.charpoly = (S * H).charpoly := by
    dsimp [K]
    rw [mul_assoc, charpoly_mul_comm P (S * P), mul_assoc, hPP]
  by_contra! h
  have hnegK : (-K).PosSemidef := by
    refine posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr ⟨hK.neg, ?_⟩
    intro t ht
    rw [← spectrum.neg_eq] at ht
    change -t ∈ spectrum ℝ K at ht
    rw [mem_spectrum_iff_isRoot_charpoly, hchar, ← mem_spectrum_iff_isRoot_charpoly] at ht
    exact neg_nonpos.mp (h (-t) ht)
  have hnegS : (-S).PosSemidef := by
    apply (hPu.posSemidef_star_left_conjugate_iff).mp
    simpa only [star_eq_conjTranspose, hP.eq, mul_neg, neg_mul] using hnegK
  exact (not_lt_of_ge (neg_nonneg.mp (hnegS.diag_nonneg (i := i)))) hi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322204.main) := by
  rintro ⟨m, n, _, hn, A, B, D, hH, hstable⟩
  let H := fromBlocks A B B.transpose D
  let S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    fromBlocks (-1) 0 0 1
  have hS : S.IsHermitian := by
    change Sᴴ = S
    ext (i | i) (j | j) <;> simp [S, conjTranspose_apply, Matrix.one_apply, eq_comm]
  have hJ : S * H = fromBlocks (-A) (-B) B.transpose D := by
    simp [S, H, fromBlocks_multiply]
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨r, hr, hrpos⟩ := exists_pos_spectrum_mul hH hS (Sum.inr i) (by simp [S])
  rw [hJ, mem_spectrum_iff_isRoot_charpoly] at hr
  have hrc : (r : ℂ) ∈ spectrum ℂ
      ((fromBlocks (-A) (-B) B.transpose D).map (algebraMap ℝ ℂ)) := by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map]
    exact hr.map (f := algebraMap ℝ ℂ)
  exact (not_lt_of_ge hrpos.le) (by simpa using hstable (r : ℂ) hrc)
