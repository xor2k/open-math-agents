import OMAStatements.S_mo_160810

theorem OMA.solution : type_of% @OMA.S_mo_160810.main := by
  refine ⟨?_, ?_⟩
  · intro R A _ _ _ q T hT
    dsimp only
    have hq1 : (↑q⁻¹ : R) * (q : R) = 1 := q.inv_mul
    have hcoeff : (↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R)) = 0 := by
      calc (↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R))
          = (↑q⁻¹ : R) * (q : R) - (↑q⁻¹ : R) - (1 - (↑q⁻¹ : R)) := by ring
        _ = 1 - (↑q⁻¹ : R) - (1 - (↑q⁻¹ : R)) := by rw [hq1]
        _ = 0 := by ring
    constructor
    · calc T * ((↑q⁻¹ : R) • T - (1 - (↑q⁻¹ : R)) • (1 : A))
          = (↑q⁻¹ : R) • (T * T) - (1 - (↑q⁻¹ : R)) • (T * 1) := by
            rw [mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
        _ = (↑q⁻¹ : R) • (((q : R) - 1) • T + (q : R) • (1 : A)) - (1 - (↑q⁻¹ : R)) • T := by
            rw [hT, mul_one]
        _ = ((↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R))) • T + ((↑q⁻¹ : R) * (q : R)) • (1 : A) := by
            rw [smul_add, smul_smul, smul_smul, add_sub_right_comm, ← sub_smul]
        _ = 1 := by rw [hcoeff, zero_smul, zero_add, hq1, one_smul]
    · calc ((↑q⁻¹ : R) • T - (1 - (↑q⁻¹ : R)) • (1 : A)) * T
          = (↑q⁻¹ : R) • (T * T) - (1 - (↑q⁻¹ : R)) • (1 * T) := by
            rw [sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
        _ = (↑q⁻¹ : R) • (((q : R) - 1) • T + (q : R) • (1 : A)) - (1 - (↑q⁻¹ : R)) • T := by
            rw [hT, one_mul]
        _ = ((↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R))) • T + ((↑q⁻¹ : R) * (q : R)) • (1 : A) := by
            rw [smul_add, smul_smul, smul_smul, add_sub_right_comm, ← sub_smul]
        _ = 1 := by rw [hcoeff, zero_smul, zero_add, hq1, one_smul]
  · intro R _ q a z hz
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w; simp only [OMA.S_mo_160810.heckeMul]; ext <;> ring
    · intro u v; simp only [OMA.S_mo_160810.heckeMul]; ext <;> ring
    · intro u; constructor <;> (simp only [OMA.S_mo_160810.heckeMul]; ext <;> ring)
    · simp only [OMA.S_mo_160810.heckeMul]; ext <;> ring
    · simp only [OMA.S_mo_160810.heckeMul]
      ext
      · dsimp
        calc (0 : R) * (-(↑q⁻¹ : R) * ((q : R) - 1)) + (q : R) * 1 * (↑q⁻¹ : R)
            = (q : R) * (↑q⁻¹ : R) := by ring
          _ = 1 := q.mul_inv
      · dsimp; ring
    · simp only [OMA.S_mo_160810.heckeMul, OMA.S_mo_160810.markov2]; ring
    · simp only [OMA.S_mo_160810.markov2]
      calc z ^ 2 * (-(↑q⁻¹ : R) * ((q : R) - 1)) + z * (↑q⁻¹ : R)
          = (↑q⁻¹ : R) * z * ((1 - (q : R)) * z + 1) := by ring
        _ = (↑q⁻¹ : R) * z * (1 - a ^ 2 + 1) := by rw [hz]
        _ = (↑q⁻¹ : R) * z * (2 - a ^ 2) := by ring
