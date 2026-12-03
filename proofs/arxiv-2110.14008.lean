import OMAStatements.S_arxiv_2110_14008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π q hq
  let p : ℝ := ∑ ξ, joint.val (ξ, false)
  have hjoint_nonneg : ∀ x, 0 ≤ joint.val x := joint.property.1
  have hjoint_sum : ∑ x : V × Bool, joint.val x = 1 := joint.property.2
  have hπ_nonneg : ∀ ξ, 0 ≤ π.val ξ := π.property.1
  have hπ_sum : ∑ ξ, π.val ξ = 1 := π.property.2
  have hqp : q + p = 1 := by
    have hsum : ∑ x : V × Bool, joint.val x =
        (∑ ξ, joint.val (ξ, false)) + ∑ ξ, joint.val (ξ, true) := by
      rw [Fintype.sum_prod_type_right]
      simp
      ring
    linarith
  have hp_nonneg : 0 ≤ p :=
    Finset.sum_nonneg fun ξ _ => hjoint_nonneg (ξ, false)
  have hle : ∀ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0 ≤ p * π.val ξ := by
    intro ξ
    apply max_le
    · rw [hq ξ]
      have h2 : 0 ≤ joint.val (ξ, false) := hjoint_nonneg (ξ, false)
      have h3 : (q + p) * π.val ξ = π.val ξ := by rw [hqp, one_mul]
      linarith
    · exact mul_nonneg hp_nonneg (hπ_nonneg ξ)
  calc
    ∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0
      ≤ ∑ ξ, p * π.val ξ := Finset.sum_le_sum fun ξ _ => hle ξ
    _ = p * ∑ ξ, π.val ξ := by rw [← Finset.mul_sum]
    _ = p := by rw [hπ_sum, mul_one]
