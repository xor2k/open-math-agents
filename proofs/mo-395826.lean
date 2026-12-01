import OMAStatements.S_mo_395826

open scoped BigOperators Topology
open Filter

namespace OMA.S_mo_395826

/-- The deviations of the cosine factors from one are summable by quadratic decay. -/
private theorem multipliable_factor (z : ℂ) : Multipliable (factor z) := by
  have harg := tendsto_const_div_atTop_nhds_zero_nat (z / 2)
  have hsin := Complex.isEquivalent_sin.isBigO.comp_tendsto harg
  have hquad := ((hsin.pow 2).const_mul_left (-2 : ℂ)).norm_norm
  have hsquare : Summable (fun n : ℕ => ‖(z / 2 / (n : ℂ)) ^ 2‖) := by
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    refine (hs.mul_left (‖z / 2‖ ^ 2)).congr fun n => ?_
    rw [norm_pow, norm_div (z / 2) (n : ℂ), Complex.norm_natCast, div_pow]
    exact (div_eq_mul_inv _ _).symm
  have hsum : Summable (fun n : ℕ => ‖Complex.cos (z / (n : ℂ)) - 1‖) := by
    refine (summable_of_isBigO_nat hsquare hquad).congr ?_
    intro n
    change ‖(-2 : ℂ) * Complex.sin (z / 2 / (n : ℂ)) ^ 2‖ = _
    have h : z / (n : ℂ) = 2 * (z / 2 / (n : ℂ)) := by ring
    rw [h, Complex.cos_two_mul_eq_one_sub]
    congr 1
    ring
  have hodd := hsum.comp_injective (show Function.Injective (fun n : ℕ => 2 * n + 1) by
    intro m n h
    change 2 * m + 1 = 2 * n + 1 at h
    omega)
  have hnorm : Summable (fun n => ‖factor z n - 1‖) := by
    simpa [Function.comp_def, factor] using hodd
  simpa using multipliable_one_add_of_summable hnorm

-- adapted from `vjA` in proofs/OeisA38098.conjecture1.R1.H2.R1.H1.lean
private theorem norm_cos_le_cosh_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.cosh w.im := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  calc
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
      gcongr
      exact norm_add_le _ _
    _ = Real.cosh w.im := by
      rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_I_re,
        Complex.neg_im, neg_neg, Real.cosh_eq]
      ring

private theorem norm_factor_axis (y : ℝ) (n : ℕ) :
    ‖factor ((y : ℂ) * Complex.I) n‖ = Real.cosh (y / (2 * (n : ℝ) + 1)) := by
  unfold factor
  rw [mul_div_right_comm]
  norm_cast
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _)]

private theorem norm_factor_le (x y : ℝ) (n : ℕ) :
    ‖factor ((x : ℂ) + y * Complex.I) n‖ ≤ ‖factor ((y : ℂ) * Complex.I) n‖ := by
  have him : (((x : ℂ) + y * Complex.I) / (2 * (n : ℂ) + 1)).im =
      y / (2 * (n : ℝ) + 1) := by
    rw [show (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_im]
    simp [Complex.mul_im]
  rw [norm_factor_axis]
  exact (norm_cos_le_cosh_im _).trans_eq (congrArg Real.cosh him)

private theorem horizontal_bound (x y : ℝ) :
    ‖F ((x : ℂ) + y * Complex.I)‖ ≤ ‖F ((y : ℂ) * Complex.I)‖ := by
  refine le_of_tendsto_of_tendsto'
    (multipliable_factor ((x : ℂ) + y * Complex.I)).hasProd.norm.tendsto_prod_nat
    (multipliable_factor ((y : ℂ) * Complex.I)).hasProd.norm.tendsto_prod_nat ?_
  intro k
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun n _ => norm_factor_le x y n)

/-- Bounding all but one factor by their imaginary-axis values leaves a single small factor. -/
private theorem norm_F_le_factor_mul (x y : ℝ) (n : ℕ) :
    ‖F ((x : ℂ) + y * Complex.I)‖ ≤
      ‖factor ((x : ℂ) + y * Complex.I) n‖ * ‖F ((y : ℂ) * Complex.I)‖ := by
  let f (i : ℕ) := ‖factor ((x : ℂ) + y * Complex.I) i‖
  let g (i : ℕ) := ‖factor ((y : ℂ) * Complex.I) i‖
  have hf := (multipliable_factor ((x : ℂ) + y * Complex.I)).hasProd.norm.tendsto_prod_nat
  have hg := (multipliable_factor ((y : ℂ) * Complex.I)).hasProd.norm.tendsto_prod_nat
  change _ ≤ f n * _
  refine le_of_tendsto_of_tendsto hf (hg.const_mul (f n)) ?_
  filter_upwards [eventually_gt_atTop n] with k hk
  let s := Finset.range k
  have hn : n ∈ s := Finset.mem_range.mpr hk
  change (∏ i ∈ s, f i) ≤ f n * ∏ i ∈ s, g i
  have hg_erase : (∏ i ∈ s.erase n, g i) ≤ ∏ i ∈ s, g i := by
    rw [← Finset.prod_erase_mul s g hn]
    apply le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    simpa only [g, norm_factor_axis] using Real.one_le_cosh (y / (2 * (n : ℝ) + 1))
  rw [← Finset.mul_prod_erase s f hn]
  exact mul_le_mul_of_nonneg_left
    ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_factor_le x y i)).trans
      hg_erase) (norm_nonneg _)

private theorem horizontal_small (y a ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, a ≤ x ∧ ‖F ((x : ℂ) + y * Complex.I)‖ < ε := by
  let x (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) * (Real.pi / 2)
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have hx : Tendsto x atTop atTop := by
    apply Tendsto.atTop_mul_const (by positivity : 0 < Real.pi / 2)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hodd
  have hshift : Tendsto (fun n : ℕ => (y * Complex.I) / (2 * (n : ℂ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat ((y : ℂ) * Complex.I)).comp hodd
  have harg : Tendsto (fun n : ℕ => ((x n : ℂ) + y * Complex.I) / (2 * (n : ℂ) + 1))
      atTop (𝓝 ((Real.pi : ℂ) / 2)) := by
    rw [← add_zero ((Real.pi : ℂ) / 2)]
    refine (tendsto_const_nhds.add hshift).congr fun n => ?_
    have hn : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
    rw [add_div, show (x n : ℂ) / (2 * (n : ℂ) + 1) = (Real.pi : ℂ) / 2 by
      unfold x
      push_cast
      field_simp]
  have hsmall : Tendsto
      (fun n => ‖factor ((x n : ℂ) + y * Complex.I) n‖ * ‖F ((y : ℂ) * Complex.I)‖)
      atTop (𝓝 0) := by
    simpa only [factor, Complex.cos_pi_div_two, norm_zero, zero_mul, Function.comp_def] using
      ((Complex.continuous_cos.tendsto _).comp harg).norm.mul_const ‖F ((y : ℂ) * Complex.I)‖
  obtain ⟨n, ha, hlt⟩ := ((tendsto_atTop.mp hx a).and
    ((tendsto_order.mp hsmall).2 ε hε)).exists
  exact ⟨x n, ha, (norm_F_le_factor_mul (x n) y n).trans_lt hlt⟩

end OMA.S_mo_395826

theorem OMA.solution : type_of% @OMA.S_mo_395826.main :=
  ⟨OMA.S_mo_395826.multipliable_factor, OMA.S_mo_395826.horizontal_bound,
    OMA.S_mo_395826.horizontal_small⟩
