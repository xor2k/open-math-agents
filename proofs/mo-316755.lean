import OMAStatements.S_mo_316755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316755.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ A
    constructor
    · intro h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) h
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
      rw [Matrix.det_fin_two]
      linear_combination h01
    · intro hdet
      rw [Matrix.det_fin_two] at hdet
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · calc -(A 1 0 * A 0 1) + A 0 0 * A 1 1 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by ring
          _ = 1 := hdet
      · calc -(A 1 1 * A 0 0) + A 0 1 * A 1 0 = -(A 0 0 * A 1 1 - A 0 1 * A 1 0) := by ring
          _ = -1 := by rw [hdet]
      · ring
  · intro F _ n c hn
    dsimp only
    set J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks 0 1 (-1) 0
    have hlhs : (c • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)).transpose * J * (c • 1) =
        (c ^ 2) • J := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
    rw [hlhs]
    constructor
    · intro h
      have h0 := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F ↦
        M (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩)) h
      simp [J, Matrix.fromBlocks_apply₁₂] at h0
      exact h0
    · intro hc
      rw [sq_eq_one_iff.mpr hc, one_smul]
  · intro F _ n h2
    have hdet : (-(1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F)).det = -1 := by
      rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one, pow_succ, pow_mul]
      norm_num
    refine ⟨hdet, ?_⟩
    rw [hdet]
    intro h
    exact h2 (by linear_combination -h)
