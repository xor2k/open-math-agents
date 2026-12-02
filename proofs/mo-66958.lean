import OMAStatements.S_mo_66958

open scoped MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_66958.main := by
  intro N hN W hstable
  let upper : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  let lower : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hUpper : upper ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp [upper]
  have hLower : lower ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp [lower]
  have hNq : (N : ℚ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have upperStep (v : Fin 2 → ℚ) (hv : v ∈ W) : ![v 1, 0] ∈ W := by
    have h := W.smul_mem (N : ℚ)⁻¹ (W.sub_mem (hstable upper hUpper v hv) hv)
    convert h using 1
    ext i
    fin_cases i <;>
      simp [upper, Matrix.vecHead, Matrix.vecTail, hNq]
  have lowerStep (v : Fin 2 → ℚ) (hv : v ∈ W) : ![0, v 0] ∈ W := by
    have h := W.smul_mem (N : ℚ)⁻¹ (W.sub_mem (hstable lower hLower v hv) hv)
    convert h using 1
    ext i
    fin_cases i <;>
      simp [lower, Matrix.vecHead, Matrix.vecTail, hNq]
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨v, hv, hv0⟩ := (W.ne_bot_iff).mp hW
  have basis : (![1, 0] : Fin 2 → ℚ) ∈ W ∧ (![0, 1] : Fin 2 → ℚ) ∈ W := by
    by_cases h : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro hz
        apply hv0
        ext i
        fin_cases i
        · exact hz
        · exact h
      have he : (![0, 1] : Fin 2 → ℚ) ∈ W := by
        convert W.smul_mem (v 0)⁻¹ (lowerStep v hv) using 1
        ext i
        fin_cases i <;> simp [h0]
      exact ⟨by simpa using upperStep ![0, 1] he, he⟩
    · have he : (![1, 0] : Fin 2 → ℚ) ∈ W := by
        convert W.smul_mem (v 1)⁻¹ (upperStep v hv) using 1
        ext i
        fin_cases i <;> simp [h]
      exact ⟨he, by simpa using lowerStep ![1, 0] he⟩
  apply top_unique
  intro v _
  convert W.add_mem (W.smul_mem (v 0) basis.1) (W.smul_mem (v 1) basis.2) using 1
  ext i
  fin_cases i <;> simp
