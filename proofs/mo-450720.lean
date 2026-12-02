import OMAStatements.S_mo_450720

open OMA.S_mo_450720 Quaternion
open scoped Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  have hre (x : ℍ[ℝ]) : (φ x).re = x.re := rfl
  have himI (x : ℍ[ℝ]) : (φ x).imI = -x.imI := rfl
  have himJ (x : ℍ[ℝ]) : (φ x).imJ = x.imJ := rfl
  have himK (x : ℍ[ℝ]) : (φ x).imK = x.imK := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    ext <;> simp [hre, himI, himJ, himK, add_comm]
  · intro r q
    ext <;> simp [hre, himI, himJ, himK]
  · ext <;> simp [hre, himI, himJ, himK]
  · intro p q
    ext <;> simp [hre, himI, himJ, himK] <;> ring
  · intro q
    ext <;> simp [hre, himI, himJ, himK]
  · intro q
    have h1 : (qi : ℍ[ℝ]).re = 0 := rfl
    have h2 : (qi : ℍ[ℝ]).imI = 1 := rfl
    have h3 : (qi : ℍ[ℝ]).imJ = 0 := rfl
    have h4 : (qi : ℍ[ℝ]).imK = 0 := rfl
    have hqi_inv : qi⁻¹ = -qi := by
      rw [Quaternion.inv_def]
      have hnorm : Quaternion.normSq qi = 1 := by
        simp [Quaternion.normSq, h1, h2, h3, h4]
      rw [hnorm, inv_one, one_smul]
      ext <;> simp [h1, h2, h3, h4]
    rw [hqi_inv]
    ext <;> simp [hre, himI, himJ, himK, h1, h2, h3, h4]
