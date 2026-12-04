import OMAStatements.S_arxiv_2109_05647

open OMA.S_arxiv_2109_05647

lemma arxiv210905647_rpow_bound {p q : ℝ} (hp : 0 ≤ p)
    (hq : q ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) :
    |q ^ (-p) - 1| ≤ (p * (1 / 2 : ℝ) ^ (-p - 1)) * |q - 1| := by
  have hderiv : ∀ y ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ),
      HasDerivWithinAt (fun z : ℝ => z ^ (-p)) ((-p) * y ^ (-p - 1))
        (Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) y := by
    intro y hy
    have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    exact (Real.hasDerivAt_rpow_const (Or.inl hypos.ne')).hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ),
      ‖(-p) * y ^ (-p - 1)‖ ≤ p * (1 / 2 : ℝ) ^ (-p - 1) := by
    intro y hy
    have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hp,
      abs_of_pos (Real.rpow_pos_of_pos hypos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hy.1 (by linarith)) hp
  have hone : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := by
    norm_num [Set.mem_Icc]
  simpa only [Real.norm_eq_abs, Real.one_rpow] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_Icc _ _) hone hq

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_05647.main := by
  intro N s hN _ hs
  let p : ℝ := ((N : ℝ) - 2 * s) / 2
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 ≤ p := by
    dsimp [p]
    linarith
  let D : ℝ := p * (1 / 2 : ℝ) ^ (-p - 1)
  have hD : 0 ≤ D := mul_nonneg hp (Real.rpow_pos_of_pos (by norm_num) _).le
  let A : ℝ := |rieszConstant N s| * D * 3
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (abs_nonneg _) hD) (by norm_num)
  refine ⟨A + 1, by linarith, ?_⟩
  intro M t t' hM ht htt' ω ω' hω hω'
  have htpos : 0 < t := by linarith
  have htone : 1 ≤ t := by linarith
  let x : ℝ := Real.exp (t - t')
  have hx : 0 < x := Real.exp_pos _
  have hxle : x ≤ t ^ (-M) := by
    calc
      x ≤ Real.exp (Real.log t * (-M)) := by
        apply Real.exp_le_exp.mpr
        linarith only [htt']
      _ = t ^ (-M) := (Real.rpow_def_of_pos htpos _).symm
  have hxsmall : x ≤ 1 / 8 := by
    calc
      x ≤ t ^ (-M) := hxle
      _ ≤ t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le htone (by linarith)
      _ ≤ 1 / 8 := by
        rw [Real.rpow_neg htpos.le, Real.rpow_one, one_div]
        exact inv_anti₀ (by norm_num) ht
  let a : ℝ := inner ℝ ω ω'
  have ha : |a| ≤ 1 := by
    simpa [a, hω, hω'] using abs_real_inner_le_norm ω ω'
  have haxlow : x * (-1) ≤ x * a :=
    mul_le_mul_of_nonneg_left (neg_le_of_abs_le ha) hx.le
  have haxhigh : x * a ≤ x * 1 :=
    mul_le_mul_of_nonneg_left (le_of_abs_le ha) hx.le
  have hxone : x ≤ 1 := by linarith
  have hx2 : x ^ 2 ≤ x := by
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hxone)]
  let q : ℝ := 1 + x ^ 2 - 2 * x * a
  have hqdist : |q - 1| ≤ 3 * x := by
    apply abs_le.mpr
    dsimp [q]
    constructor <;> nlinarith only [haxlow, haxhigh, hx2, sq_nonneg x, hx.le]
  have hq : q ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := by
    constructor
    · linarith only [neg_le_of_abs_le hqdist, hxsmall]
    · linarith only [le_of_abs_le hqdist, hxsmall]
  have hqpos : 0 < q := lt_of_lt_of_le (by norm_num) hq.1
  have hexp2 : Real.exp (2 * (t - t')) = x ^ 2 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (t - t') 2
  have hkernel : kernel N s (t - t') a = rieszConstant N s * q ^ (-p) := by
    unfold kernel
    rw [hexp2]
    change rieszConstant N s / q ^ p = _
    rw [Real.rpow_neg hqpos.le, div_eq_mul_inv]
  change |kernel N s (t - t') a - rieszConstant N s| ≤ (A + 1) * t ^ (-M)
  rw [hkernel, ← mul_sub_one, abs_mul]
  calc
    |rieszConstant N s| * |q ^ (-p) - 1| ≤ |rieszConstant N s| * (D * |q - 1|) :=
      mul_le_mul_of_nonneg_left (arxiv210905647_rpow_bound hp hq) (abs_nonneg _)
    _ ≤ |rieszConstant N s| * (D * (3 * x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqdist hD) (abs_nonneg _)
    _ = A * x := by
      dsimp [A]
      ring
    _ ≤ A * t ^ (-M) := mul_le_mul_of_nonneg_left hxle hA
    _ ≤ (A + 1) * t ^ (-M) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos htpos _).le
