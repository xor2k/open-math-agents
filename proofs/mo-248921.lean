import OMAStatements.S_mo_248921

open OMA.S_mo_248921
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ _ _ hopt
  dsimp only
  obtain ⟨hadd, hmin⟩ := hopt
  have hnonneg : 0 ≤ l1 a - (l1 u + t * l2 v) := by
    apply sub_nonneg.mpr
    simpa [l2] using hmin 0
  have htriangle : l1 a ≤ l1 u + l1 v := by
    rw [← hadd]
    simp only [l1, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)
  have hcauchy : l1 v ≤ Real.sqrt (n : ℝ) * l2 v := by
    simpa [l1, l2, sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun _ => (1 : ℝ)) (fun i => |v i|)
  have hupper : l1 a - (l1 u + t * l2 v) ≤ (Real.sqrt (n : ℝ) - t) * l2 v := by
    linarith only [htriangle, hcauchy]
  refine ⟨⟨hnonneg, hupper⟩, ?_, ?_⟩
  · intro δ hδ hδa
    have ha (i : Fin n) : 0 ≤ a i := hδ.trans (hδa i)
    have hd (i : Fin n) : 0 ≤ a i - δ := sub_nonneg.mpr (hδa i)
    have hl1_sub_const : l1 (a - fun _ => δ) = l1 a - (n : ℝ) * δ := by
      simp [l1, abs_of_nonneg (ha _), abs_of_nonneg (hd _), Finset.sum_sub_distrib]
    have hl2_const : l2 (fun _ : Fin n => δ) = Real.sqrt (n : ℝ) * δ := by
      simp [l2, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    have hcomp := hmin (fun _ => δ)
    rw [hl1_sub_const, hl2_const] at hcomp
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc
      (Real.sqrt (n : ℝ) - t) * (Real.sqrt (n : ℝ) * δ) =
          (n : ℝ) * δ - t * (Real.sqrt (n : ℝ) * δ) := by
            rw [sub_mul, ← mul_assoc, ← pow_two, hsq]
      _ ≤ _ := by linarith only [hcomp]
  · intro ht
    have hy : l2 v = 0 := by
      apply le_antisymm _ (Real.sqrt_nonneg _)
      by_contra! hypos
      have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr ht) hypos
      exact (not_lt_of_ge hnonneg) (hupper.trans_lt hneg)
    refine ⟨?_, hy⟩
    rw [hy, mul_zero] at hupper hnonneg
    linarith only [hupper, hnonneg]
