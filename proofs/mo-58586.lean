import OMAStatements.S_mo_58586

open Matrix
open scoped BigOperators

namespace OMA.S_mo_58586

/-- A vector that vanishes outside the chosen set has the stated local row residual. -/
private theorem rowResidual_eq_mulVec_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (hM : ∀ i j, j ∉ neighbors i → M i j = 0)
    (S : Finset (Fin n)) (z : Fin n → ℝ) (hz : ∀ j ∉ S, z j = 0) (i : Fin n) :
    rowResidual M q S (fun j => z j.val) i = (M *ᵥ z) i + q i := by
  rw [rowResidual, Matrix.mulVec_apply_eq_sum, add_comm (q i)]
  congr 1
  calc
    (∑ j : S, if j.val ∈ neighbors i then M i j.val * z j.val else 0) =
        ∑ j : S, M i j.val * z j.val := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val ∈ neighbors i
      · rw [if_pos hj]
      · simp [hj, hM i j.val hj]
    _ = ∑ j ∈ S, M i j * z j := S.sum_coe_sort (fun j => M i j * z j)
    -- adapted from `OMA.solution` in mo-440072.lean
    _ = ∑ j : Fin n, M i j * z j :=
      Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hz j hj]

end OMA.S_mo_58586

open OMA.S_mo_58586

theorem OMA.solution : type_of% @OMA.S_mo_58586.main := by
  intro n M q hM
  classical
  constructor
  · rintro ⟨z, hz, hw, hdot⟩
    have hprod : ∀ i ∈ (Finset.univ : Finset (Fin n)), z i * ((M *ᵥ z) i + q i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hz i) (hw i))).mp hdot
    let S := Finset.univ.filter fun i => (M *ᵥ z) i + q i = 0
    have hzero : ∀ i ∉ S, z i = 0 := by
      intro i hi
      refine (mul_eq_zero.mp (hprod i (Finset.mem_univ i))).resolve_right ?_
      intro h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    refine ⟨S, fun j => z j.val, fun j => hz j.val, ?_, ?_⟩
    · intro i hi
      rw [rowResidual_eq_mulVec_add M q hM S z hzero i]
      exact (Finset.mem_filter.mp hi).2
    · intro i _
      rw [rowResidual_eq_mulVec_add M q hM S z hzero i]
      exact hw i
  · rintro ⟨S, x, hx, hS, hSc⟩
    let z (i : Fin n) : ℝ := if hi : i ∈ S then x ⟨i, hi⟩ else 0
    have hzero (i : Fin n) (hi : i ∉ S) : z i = 0 := by
      simp [z, hi]
    have hrestrict : (fun j : S => z j.val) = x := by
      funext j
      simp [z, j.property]
    have hrow (i : Fin n) : rowResidual M q S x i = (M *ᵥ z) i + q i := by
      simpa only [hrestrict] using rowResidual_eq_mulVec_add M q hM S z hzero i
    refine ⟨z, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ S
      · simpa [z, hi] using hx ⟨i, hi⟩
      · simp [hzero i hi]
    · intro i
      rw [← hrow i]
      by_cases hi : i ∈ S
      · simp [hS i hi]
      · exact hSc i hi
    · unfold dotProduct
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · simp [← hrow i, hS i hi]
      · simp [hzero i hi]
