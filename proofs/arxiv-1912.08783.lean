import OMAStatements.S_arxiv_1912_08783

open Coalgebra HopfAlgebra WithConv
open scoped Coalgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  let left : WithConv (H →ₗ[k] H) := toConv (LinearMap.mulLeft k z)
  let right : WithConv (H →ₗ[k] H) := toConv (LinearMap.mulRight k z)
  let S : WithConv (H →ₗ[k] H) := toConv (antipode k)
  have left_mul_antipode (h : H) : (left * S) h = counit (R := k) h • z := by
    rw [(ℛ k h).convMul_apply]
    change (∑ i ∈ (ℛ k h).index, (z * (ℛ k h).left i) * antipode k ((ℛ k h).right i)) = _
    rw [Finset.sum_congr rfl (fun i _ => mul_assoc z _ _), ← Finset.mul_sum,
      sum_mul_antipode_eq_smul (ℛ k h), mul_smul_comm, mul_one]
  rw [Semigroup.mem_center_iff]
  constructor
  · intro invariant
    have eq_conv : right * S = left * S := by
      apply WithConv.ext
      apply LinearMap.ext
      intro h
      exact (invariant h).trans (left_mul_antipode h).symm
    have eq_mul : right = left := by
      simpa only [mul_assoc, S, LinearMap.antipode_mul_id, mul_one] using
        congrArg (fun f => f * toConv (LinearMap.id : H →ₗ[k] H)) eq_conv
    intro h
    exact congrArg (fun f : WithConv (H →ₗ[k] H) => f h) eq_mul
  · intro central
    have eq_mul : right = left := by
      apply WithConv.ext
      apply LinearMap.ext
      exact central
    intro h
    change (right * S) h = _
    rw [eq_mul, left_mul_antipode]
