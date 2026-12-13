import OMAStatements.S_mo_251256
import Mathlib.Analysis.PSeries

theorem OMA.solution : type_of% @OMA.S_mo_251256.main := by
  intro d c lam s hd hc hlam hs
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hp : (2 : ℝ) / d * (-s.re) < -1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd']
    linarith
  have hsum := ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr hp)).mul_left (c ^ (-s.re))
  have habs : Summable (fun n : ℕ => ‖(lam n : ℂ) ^ (-s)‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum
    intro n
    have hpos : 0 < c * ((n + 1 : ℝ) ^ ((2 : ℝ) / d)) := by positivity
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hpos.trans_le (hlam n)), Complex.neg_re]
    refine (Real.rpow_le_rpow_of_nonpos hpos (hlam n) (by linarith : -s.re ≤ 0)).trans_eq ?_
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul (by positivity)]
    simp
  exact ⟨habs, habs.of_norm⟩
