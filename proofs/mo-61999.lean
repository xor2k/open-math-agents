import OMAStatements.S_mo_61999

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_61999.main := by
  intro n T f x S
  constructor
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        change T (S^[k] x) + f (S^[k] x) = _
        rw [congrArg T ih, map_add, map_sum]
        rw [Nat.succ_sub_one, Finset.sum_range_succ, Nat.sub_self, pow_zero,
          Module.End.one_apply, pow_succ', Module.End.mul_apply, ← add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ', Module.End.mul_apply]
  · intro a b ha hb hab hT hf
    -- Robert Israel's geometric decay argument applies with one step and factor a + b.
    have hc : 0 ≤ a + b := add_nonneg ha hb
    have hstep (y : OMA.S_mo_61999.E n) : ‖S y‖ ≤ (a + b) * ‖y‖ :=
      calc
        ‖S y‖ ≤ ‖T y‖ + ‖f y‖ := norm_add_le _ _
        _ ≤ a * ‖y‖ + b * ‖y‖ := add_le_add (hT y) (hf y)
        _ = (a + b) * ‖y‖ := (add_mul a b ‖y‖).symm
    have hbound (k : ℕ) : ‖S^[k] x‖ ≤ (a + b) ^ k * ‖x‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          calc
            ‖S (S^[k] x)‖ ≤ (a + b) * ‖S^[k] x‖ := hstep _
            _ ≤ (a + b) * ((a + b) ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih hc
            _ = (a + b) ^ k.succ * ‖x‖ := by rw [pow_succ', mul_assoc]
    have hlim : Filter.Tendsto (fun k : ℕ => (a + b) ^ k * ‖x‖) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hab).mul_const ‖x‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (Filter.Tendsto.squeeze tendsto_const_nhds hlim (fun _ => norm_nonneg _) hbound)
