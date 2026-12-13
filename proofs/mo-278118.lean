import OMAStatements.S_mo_278118
import Mathlib.LinearAlgebra.Matrix.Transvection

open OMA.S_mo_278118 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_278118.main := by
  intro K _ n m hm hmn
  let z : Fin n := ⟨0, by omega⟩
  have contains (W : Submodule K (Fin n → K))
      (hW : ∀ g, isBorel g → ∀ w ∈ W, g.mulVec w ∈ W)
      (hne : W ≠ ⊥) : Pi.single z (1 : K) ∈ W := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    by_cases h : ∃ j, j ≠ z ∧ w j ≠ 0
    · obtain ⟨j, hj, hjw⟩ := h
      have hb : isBorel (transvection z j (w j)⁻¹) := by
        constructor
        · rw [det_transvection_of_ne z j hj.symm]
          exact isUnit_one
        · intro a b hba
          have hza : z ≠ a := by
            intro he
            subst a
            exact Nat.not_lt_zero _ hba
          simp [transvection, one_apply, hba.ne', single_apply_of_row_ne hza]
      have ht := W.sub_mem (hW _ hb w hw) hw
      simpa [transvection, add_mulVec, single_mulVec_eq, hjw] using ht
    · push_neg at h
      have hz : w z ≠ 0 := by
        intro he
        apply hw0
        funext i
        by_cases hi : i = z
        · exact hi ▸ he
        · exact h i hi
      have he : (w z)⁻¹ • w = Pi.single z (1 : K) := by
        funext i
        by_cases hi : i = z
        · subst i
          simp [hz]
        · simp [Pi.single_eq_of_ne hi, h i hi]
      rw [← he]
      exact W.smul_mem _ hw
  refine ⟨?_, fun W _ => contains W, ?_⟩
  · intro g hg v hv i hi
    change (∑ j, g i j * v j) = 0
    apply Finset.sum_eq_zero
    intro j _
    rcases lt_or_ge j i with hji | hij
    · rw [hg.2 i j hji, zero_mul]
    · rw [hv j (hi.trans hij), mul_zero]
  · intro W₁ W₂ _ _ h₁ h₂ _ hmeet
    by_contra! h
    have he : Pi.single z (1 : K) ∈ W₁ ⊓ W₂ :=
      ⟨contains W₁ h₁ h.1, contains W₂ h₂ h.2⟩
    rw [hmeet, Submodule.mem_bot] at he
    simpa using congrFun he z
