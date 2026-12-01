import OMAStatements.S_mo_382591

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_382591.main := by
  intro A eigenvalue x heigenvalue hx anchors c hcoeff hdom
  obtain ⟨hxpos, hxsum⟩ := hx
  have hxnonneg (i : ℕ) : 0 ≤ x i := (hxpos i).le
  -- Summing the row inequalities against the eigenvector bounds each coordinate.
  have hbound (i : ℕ) : x i ≤ ∑ a ∈ anchors, c a i * x a := by
    have hsum : HasSum
        (fun j ↦ ∑ a ∈ anchors, c a i * ((A a j : ℝ) * x j))
        (∑ a ∈ anchors, c a i * (eigenvalue * x a)) :=
      hasSum_sum fun a _ ↦ (hxsum a).mul_left (c a i)
    apply (mul_le_mul_iff_right₀ heigenvalue).mp
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm eigenvalue]
    refine hasSum_le (fun j ↦ ?_) (hxsum i) hsum
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hdom i j) (hxnonneg j)
  have hmajorant : Summable (fun i ↦ ∑ a ∈ anchors, c a i * x a) :=
    summable_sum fun a ha ↦ ((hcoeff a ha).2).mul_right (x a)
  have hxsummable : Summable x :=
    Summable.of_nonneg_of_le hxnonneg hbound hmajorant
  let total := ∑' i, x i
  have htotal : 0 < total := hxsummable.tsum_pos hxnonneg 0 (hxpos 0)
  refine ⟨fun i ↦ x i / total, ⟨fun i ↦ div_pos (hxpos i) htotal, ?_⟩, ?_⟩
  · intro i
    simpa only [mul_div_assoc] using (hxsum i).div_const total
  · rw [← div_self htotal.ne']
    exact hxsummable.hasSum.div_const total
