import OMAStatements.S_mo_251013

/-!
For real `s` in `(1, 2)`, `log (s - 1) < 0` and `(riemannZeta s).re > 0`,
so their product is strictly negative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s hs1 _hs2
  have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hre : 1 < (s : ℂ).re := by simpa using hs1
  have hzeta : riemannZeta (s : ℂ) = ∑' n : ℕ, ((1 / ((n + 1 : ℝ) ^ s) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    refine tsum_congr fun n => ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hpow : (n + 1 : ℂ) ^ (s : ℂ) = (((n + 1 : ℝ) ^ s : ℝ) : ℂ) := by
      have h1 : (n + 1 : ℂ) = (((n + 1 : ℝ) : ℂ)) := by push_cast; rfl
      rw [h1, ← Complex.ofReal_cpow hn s]
    rw [hpow]
    push_cast
    rfl
  have hsum : Summable (fun n : ℕ => 1 / ((n + 1 : ℝ) ^ s)) := by
    have h := Real.summable_nat_rpow_inv.mpr hs1
    simpa [one_div, Function.comp_def, Nat.cast_succ] using h.comp_injective Nat.succ_injective
  have hzeta_re : (riemannZeta (s : ℂ)).re = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s) := by
    rw [hzeta, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hpos : 0 < (riemannZeta (s : ℂ)).re := by
    rw [hzeta_re]
    exact hsum.tsum_pos (fun n => by positivity) 0 (by positivity)
  exact mul_neg_of_neg_of_pos hlog hpos
