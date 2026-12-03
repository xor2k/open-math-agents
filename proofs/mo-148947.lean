import OMAStatements.S_mo_148947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg hmin
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨c * ε ^ 2 / (B + 1), by positivity, fun w' hw' => ?_⟩
  have h1 := hmin w (x w')
  have h2 := hmin w' (x w)
  have hcomm : dist (x w') (x w) = dist (x w) (x w') := dist_comm (x w') (x w)
  have hsq : 2 * c * dist (x w') (x w) ^ 2 ≤ (w - w') * (g (x w') - g (x w)) := by
    calc 2 * c * dist (x w') (x w) ^ 2
        = c * dist (x w) (x w') ^ 2 + c * dist (x w') (x w) ^ 2 := by rw [hcomm]; ring
      _ ≤ (w * g (x w') + h (x w') - (w * g (x w) + h (x w))) +
          (w' * g (x w) + h (x w) - (w' * g (x w') + h (x w'))) := by linarith
      _ = (w - w') * (g (x w') - g (x w)) := by ring
  have habs_g : |g (x w') - g (x w)| ≤ 2 * B := by
    have := abs_sub (g (x w')) (g (x w))
    have := hg (x w')
    have := hg (x w)
    linarith
  have hle : (w - w') * (g (x w') - g (x w)) ≤ |w - w'| * (2 * B) := by
    calc (w - w') * (g (x w') - g (x w))
        ≤ |(w - w') * (g (x w') - g (x w))| := le_abs_self _
      _ = |w - w'| * |g (x w') - g (x w)| := abs_mul _ _
      _ ≤ |w - w'| * (2 * B) := mul_le_mul_of_nonneg_left habs_g (abs_nonneg _)
  have hdist : |w - w'| = dist w' w := by
    rw [Real.dist_eq, abs_sub_comm]
  have hbound : dist (x w') (x w) ^ 2 ≤ (B / c) * dist w' w := by
    have hmul : 2 * c * dist (x w') (x w) ^ 2 ≤ 2 * c * ((B / c) * dist w' w) := by
      have hc0 : c ≠ 0 := hc.ne'
      calc 2 * c * dist (x w') (x w) ^ 2
          ≤ |w - w'| * (2 * B) := hsq.trans hle
        _ = dist w' w * (2 * B) := by rw [hdist]
        _ = 2 * c * ((B / c) * dist w' w) := by field_simp [hc0]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hlt_sq : dist (x w') (x w) ^ 2 < ε ^ 2 := by
    calc dist (x w') (x w) ^ 2
        ≤ (B / c) * dist w' w := hbound
      _ ≤ (B / c) * (c * ε ^ 2 / (B + 1)) :=
          mul_le_mul_of_nonneg_left hw'.le (by positivity)
      _ = (B / (B + 1)) * ε ^ 2 := by
          have hc0 : c ≠ 0 := hc.ne'
          field_simp [hc0]
      _ < 1 * ε ^ 2 := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          rw [div_lt_one (by positivity)]
          linarith
      _ = ε ^ 2 := one_mul _
  nlinarith [dist_nonneg (x := x w') (y := x w)]
