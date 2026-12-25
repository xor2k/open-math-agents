import OMAStatements.S_mo_284154
import Mathlib

open OMA.S_mo_284154

theorem OMA.solution : type_of% @OMA.S_mo_284154.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact operator-algebra Dirac-signature identities
    intro R _ d ds hd hds
    dsimp only
    have hd_r : ∀ x : R, d * (d * x) = 0 := fun x => by rw [← mul_assoc, hd, zero_mul]
    have hd_l : ∀ x : R, x * d * d = 0 := fun x => by rw [mul_assoc, hd, mul_zero]
    have hds_r : ∀ x : R, ds * (ds * x) = 0 := fun x => by rw [← mul_assoc, hds, zero_mul]
    have hds_l : ∀ x : R, x * ds * ds = 0 := fun x => by rw [mul_assoc, hds, mul_zero]
    have hD2 : d * ds + ds * d = (d + ds) * (d + ds) := by
      rw [add_mul, mul_add, mul_add, hd, hds, zero_add, add_zero]
    have hΔd : (d * ds + ds * d) * d = d * (d * ds + ds * d) := by
      simp only [add_mul, mul_add, hd_l, hd_r, add_zero, zero_add, mul_assoc]
    have hΔds : (d * ds + ds * d) * ds = ds * (d * ds + ds * d) := by
      simp only [add_mul, mul_add, hds_l, hds_r, add_zero, zero_add, mul_assoc]
    have hΔD : (d * ds + ds * d) * (d + ds) = (d + ds) * (d * ds + ds * d) := by
      calc (d * ds + ds * d) * (d + ds)
          = (d * ds + ds * d) * d + (d * ds + ds * d) * ds := mul_add _ _ _
        _ = d * (d * ds + ds * d) + ds * (d * ds + ds * d) := by rw [hΔd, hΔds]
        _ = (d + ds) * (d * ds + ds * d) := (add_mul _ _ _).symm
    have hΔS : (d * ds + ds * d) * (d * ds - ds * d) = (d * ds - ds * d) * (d * ds + ds * d) := by
      rw [mul_sub, sub_mul, ← mul_assoc (d * ds + ds * d) d ds, hΔd, mul_assoc d, hΔds,
          ← mul_assoc (d * ds + ds * d) ds d, hΔds, mul_assoc ds, hΔd,
          mul_assoc d ds (d * ds + ds * d), mul_assoc ds d (d * ds + ds * d)]
    have hS2 : (d * ds - ds * d) * (d * ds - ds * d) = (d * ds + ds * d) * (d * ds + ds * d) := by
      have h1 : d * ds * (ds * d) = 0 := by
        calc d * ds * (ds * d) = d * (ds * ds) * d := by simp only [mul_assoc]
          _ = 0 := by rw [hds, mul_zero, zero_mul]
      have h2 : ds * d * (d * ds) = 0 := by
        calc ds * d * (d * ds) = ds * (d * d) * ds := by simp only [mul_assoc]
          _ = 0 := by rw [hd, mul_zero, zero_mul]
      rw [sub_mul, mul_sub, mul_sub, add_mul, mul_add, mul_add, h1, h2]
      simp only [sub_zero, zero_sub, sub_neg_eq_add, add_zero, zero_add]
    have hSD : (d * ds - ds * d) * (d + ds) = -((d + ds) * (d * ds - ds * d)) := by
      simp only [sub_mul, mul_add, add_mul, mul_sub, hd_l, hd_r, hds_l, hds_r,
        add_zero, zero_add, sub_zero, zero_sub, neg_sub, mul_assoc]
      abel
    exact ⟨hD2, hΔd, hΔds, hΔD, hΔS, hS2, hSD⟩
  · -- (2) Spectral homotopy of symbols
    intro lam ε t hlam hε
    dsimp only
    have heq : lam ^ ((-1 + t) / 2) * (ε * lam) = ε * lam ^ ((1 + t) / 2) := by
      have hp : lam ^ ((-1 + t) / 2) * lam = lam ^ ((1 + t) / 2) := by
        conv_lhs => arg 2; rw [← Real.rpow_one lam]
        rw [← Real.rpow_add hlam]; congr 1; ring
      calc lam ^ ((-1 + t) / 2) * (ε * lam) = ε * (lam ^ ((-1 + t) / 2) * lam) := by ring
        _ = ε * lam ^ ((1 + t) / 2) := by rw [hp]
    have hp_pos : 0 < lam ^ ((1 + t) / 2) := Real.rpow_pos_of_pos hlam _
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    have habs : |lam ^ ((-1 + t) / 2) * (ε * lam)| = lam ^ ((1 + t) / 2) := by
      rw [heq, abs_mul, hε_abs, one_mul, abs_of_pos hp_pos]
    refine ⟨heq, habs, by rw [habs]; exact hp_pos, ?_⟩
    rw [habs, heq, mul_div_cancel_right₀ _ hp_pos.ne']
  · -- (3) Bounded transform odd and |F(x)| < 1
    intro x
    refine ⟨?_, ?_⟩
    · unfold boundedTransform; rw [neg_sq, neg_div]
    · unfold boundedTransform
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
      have h1 : |x| ^ 2 < (Real.sqrt (1 + x ^ 2)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [abs_nonneg x, Real.sqrt_nonneg (1 + x ^ 2)]
  · -- (4) Strict monotonicity of F(x) = x / sqrt(1 + x^2)
    refine strictMono_of_deriv_pos fun x => ?_
    have hden_pos : 0 < 1 + x ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hden_pos
    have hsq_d : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
      have hin : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 1
      have hr := hin.sqrt hden_pos.ne'
      have hv : 2 * x / (2 * Real.sqrt (1 + x ^ 2)) = x / Real.sqrt (1 + x ^ 2) := by ring
      rwa [hv] at hr
    have hF := (hasDerivAt_id' x).fun_div hsq_d hsq_pos.ne'
    change 0 < deriv (fun s : ℝ => s / Real.sqrt (1 + s ^ 2)) x
    rw [hF.deriv]
    have hnum : 1 * Real.sqrt (1 + x ^ 2) - x * (x / Real.sqrt (1 + x ^ 2)) =
        1 / Real.sqrt (1 + x ^ 2) := by
      field_simp [hsq_pos.ne']
      rw [Real.sq_sqrt hden_pos.le]; ring
    rw [hnum]
    positivity
  · -- (5) F(x)^2 -> 1 at +infty
    have hfn : (fun x : ℝ => boundedTransform x ^ 2) = fun x : ℝ => 1 - (1 + x ^ 2)⁻¹ :=
      funext fun x => by
        unfold boundedTransform
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [(by positivity : 1 + x ^ 2 ≠ 0)]; ring
    rw [hfn]
    have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop := by
      simpa [sq] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
    have hinv : Filter.Tendsto (fun x : ℝ => (1 + x ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((hsq.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr fun x => add_comm _ _)
    simpa using hinv.const_sub 1
  · -- (6) F(x)^2 -> 1 at -infty
    have hfn : (fun x : ℝ => boundedTransform x ^ 2) = fun x : ℝ => 1 - (1 + x ^ 2)⁻¹ :=
      funext fun x => by
        unfold boundedTransform
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [(by positivity : 1 + x ^ 2 ≠ 0)]; ring
    rw [hfn]
    have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atBot Filter.atTop := by
      have hn : Filter.Tendsto (fun x : ℝ => (-x) * (-x)) Filter.atBot Filter.atTop :=
        Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_neg_atBot_atTop Filter.tendsto_neg_atBot_atTop
      exact hn.congr fun x => by ring
    have hinv : Filter.Tendsto (fun x : ℝ => (1 + x ^ 2)⁻¹) Filter.atBot (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((hsq.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr fun x => add_comm _ _)
    simpa using hinv.const_sub 1
