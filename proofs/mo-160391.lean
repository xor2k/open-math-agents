import OMAStatements.S_mo_160391

open Filter Topology

namespace OMA.SectorProof

open OMA.S_mo_160391

private noncomputable def entire (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (1 - z * z - (n : ℂ) * (z + 1))

private theorem entire_differentiable (n : ℕ) : Differentiable ℂ (entire n) := by
  unfold entire
  fun_prop

private theorem weighted_bound (n : ℕ) (ε : ℝ) (z : sector) :
    Real.exp (ε * ‖(z : ℂ)‖) * ‖entire n z‖ ≤ Real.exp (ε ^ 2 + 1 - n) := by
  let w : ℂ := z
  change Real.exp (ε * ‖w‖) * ‖entire n w‖ ≤ _
  have hw : ‖w‖ < (5 / 4 : ℝ) * w.re := z.property
  have hr : 0 ≤ ‖w‖ := norm_nonneg w
  have hre : 0 ≤ w.re := by linarith
  have hdiff : 0 ≤ w.re - (4 / 5 : ℝ) * ‖w‖ := by linarith
  have hsum : 0 ≤ w.re + (4 / 5 : ℝ) * ‖w‖ := by positivity
  have hquad : ‖w‖ ^ 2 / 4 ≤ w.re * w.re - w.im * w.im := by
    have hs := mul_nonneg hdiff hsum
    have hn := Complex.sq_norm_sub_sq_re w
    nlinarith [sq_nonneg ‖w‖]
  have hlinear : 0 ≤ (n : ℝ) * w.re := mul_nonneg (Nat.cast_nonneg n) hre
  rw [entire, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.add_re]
  nlinarith [sq_nonneg (‖w‖ / 2 - ε)]

private noncomputable def tests (n : ℕ) : SectorTest where
  value z := entire n z
  holomorphic := ⟨entire n, (entire_differentiable n).differentiableOn, fun _ => rfl⟩
  rapid ε _ := ⟨Real.exp (ε ^ 2 + 1 - n), weighted_bound n ε⟩

private theorem tests_vanish : VanishesInDecay tests := by
  intro ε _ δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (ε ^ 2 + 1 - Real.log δ)
  filter_upwards [eventually_ge_atTop N] with n hn z
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine (weighted_bound n ε z).trans_lt ?_
  rw [← Real.exp_log hδ, Real.exp_lt_exp]
  linarith

end OMA.SectorProof

theorem OMA.solution : type_of% @OMA.S_mo_160391.main := by
  open OMA.SectorProof in
  intro h
  obtain ⟨L, hcont, hpair⟩ := h
  have hvalue (n : ℕ) : L (tests n) = 1 := by
    rw [hpair (entire n) (tests n) (entire_differentiable n) (fun _ => rfl)]
    simp [entire]
  have hzero := hcont tests tests_vanish
  simp only [hvalue] at hzero
  have hone : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hone hzero)
