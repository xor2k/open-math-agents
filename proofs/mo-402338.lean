import OMAStatements.S_mo_402338

namespace OMA.Mo402338Proof

open OMA.S_mo_402338

private theorem det_eq (gain : ℝ) (z : ℂ) :
    (Matrix.diagonal (fun _ => z) - closedLoop gain).det =
      cubic (1 + gain) (1 + gain) (1 / 2 + (29 / 2) * gain) z := by
  rw [Matrix.det_fin_three]
  norm_num [closedLoop, cubic, Matrix.sub_apply, Matrix.diagonal_apply]
  push_cast
  ring

private theorem cubic_stable (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : c < a * b) (z : ℂ) (hz : cubic a b c z = 0) :
    z.re < 0 := by
  by_contra! hx
  let x := z.re
  let y := z.im
  change 0 ≤ x at hx
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [cubic, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add] at hr hi
  have hre : x ^ 3 + a * x ^ 2 + b * x + c - (3 * x + a) * y ^ 2 = 0 := by
    dsimp [x, y]
    linear_combination hr
  by_cases hy : y = 0
  · rw [hy] at hre
    have hp : 0 ≤ x ^ 3 + a * x ^ 2 + b * x := by positivity
    norm_num at hre
    linarith
  · have him : y * (3 * x ^ 2 - y ^ 2 + 2 * a * x + b) = 0 := by
      dsimp [x, y]
      linear_combination hi
    have hval := (mul_eq_zero.mp him).resolve_left hy
    have hy2 : y ^ 2 = 3 * x ^ 2 + 2 * a * x + b := by
      linear_combination -hval
    have he : c - a * b -
        (8 * x ^ 3 + 8 * a * x ^ 2 + 2 * (a ^ 2 + b) * x) = 0 := by
      linear_combination hre + (3 * x + a) * hy2
    have hp : 0 ≤ 8 * x ^ 3 + 8 * a * x ^ 2 + 2 * (a ^ 2 + b) * x := by positivity
    linarith

private theorem gain_one :
    ∃ z : ℂ, (Matrix.diagonal (fun _ => z) - closedLoop 1).det = 0 ∧ 0 < z.re := by
  let z : ℂ := ⟨1 / 2, Real.sqrt 19 / 2⟩
  have hs : Real.sqrt (19 : ℝ) ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have hq : z ^ 2 - z + 5 = 0 := by
    apply Complex.ext
    · simp [z, pow_two, Complex.mul_re, Complex.sub_re, Complex.add_re]
      nlinarith only [hs]
    · simp [z, pow_two, Complex.mul_im, Complex.sub_im, Complex.add_im]
      ring
  refine ⟨z, ?_, by change (0 : ℝ) < 1 / 2; norm_num⟩
  rw [det_eq]
  calc
    cubic (1 + 1) (1 + 1) (1 / 2 + 29 / 2 * 1) z = (z + 3) * (z ^ 2 - z + 5) := by
      norm_num [cubic]
      ring
    _ = 0 := by rw [hq, mul_zero]

end OMA.Mo402338Proof

open OMA.S_mo_402338 OMA.Mo402338Proof in
theorem OMA.solution : type_of% @OMA.S_mo_402338.main := by
  have h0 : Stable 0 := by
    intro z hz
    rw [det_eq] at hz
    exact cubic_stable _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) z hz
  have h15 : Stable 15 := by
    intro z hz
    rw [det_eq] at hz
    exact cubic_stable _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) z hz
  refine ⟨det_eq, cubic_stable, h0, h15, gain_one, ?_⟩
  intro hconn
  have h1 : (1 : ℝ) ∈ {gain : ℝ | Stable gain} :=
    hconn.ordConnected.out (show (0 : ℝ) ∈ {gain : ℝ | Stable gain} from h0)
      (show (15 : ℝ) ∈ {gain : ℝ | Stable gain} from h15)
      (show (1 : ℝ) ∈ Set.Icc 0 15 from ⟨by norm_num, by norm_num⟩)
  obtain ⟨z, hz, hpos⟩ := gain_one
  exact (not_lt_of_ge hpos.le) (h1 z hz)
