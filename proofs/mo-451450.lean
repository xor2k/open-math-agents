import OMAStatements.S_mo_451450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451450.main := by
  intro n
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ => Set.Icc (-1 : Fin n → ℤ) 1) (fun _ => Set.finite_Icc _ _))
  rintro (A : Matrix (Fin n) (Fin n) ℤ) ⟨hA, -⟩ i _
  have hii : ∑ j, A i j * A i j = 1 := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hA
    simpa [Matrix.mul_apply] using this
  constructor <;> intro j <;>
  · have hle : A i j * A i j ≤ 1 := hii ▸ Finset.single_le_sum (f := fun j => A i j * A i j) (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
    simp only [Pi.neg_apply, Pi.one_apply]
    nlinarith
