import OMAReductions.R_oeis_a151800_R1
import Mathlib

/-! Write L = log x, a = L / x, y = x^(1/x) = exp a. Then x^(x^(1/x)) = exp(y L), whose derivative
is exp(y L) * (y / x) * (1 + (1 - L) a). Using exp(yL) = x exp((y-1)L) >= x (1 + (y-1) L),
y >= 1 + a, y - 1 >= a, the derivative of x^(x^(1/x)) - x is at least
(1 + aL)(1 + a)(1 + a - aL) - 1 >= 0, which holds since a L^2 <= 7/5 and a L <= 3/5
(from exp t >= e t applied at t = L/3 and t = L/2). -/

namespace A151800

lemma alg {a L : ℝ} (ha : 0 ≤ a) (hL : 1 ≤ L) (h1 : a * L ^ 2 ≤ 7 / 5) (h2 : a * L ≤ 3 / 5) :
    1 ≤ (1 + a * L) * (1 + a) * (1 + a - a * L) := by
  have haL : a * L * (L - 1) ≤ 7 / 5 := by nlinarith
  have ha1 : a ≤ 1 := by nlinarith
  have : 0 ≤ a * (2 + a - (1 + a) * (a * L * (L - 1))) := by
    apply mul_nonneg ha; nlinarith [mul_nonneg ha ha, mul_nonneg ha (sub_nonneg.2 haL)]
  nlinarith

lemma expbound (t : ℝ) : Real.exp 1 * t ≤ Real.exp t := by
  have h := Real.add_one_le_exp (t - 1)
  rw [Real.exp_sub] at h
  have h0 := Real.exp_pos 1
  have : t - 1 + 1 ≤ Real.exp t / Real.exp 1 := h
  rw [le_div_iff₀ h0] at this
  nlinarith

lemma deriv_ineq (x : ℝ) (hx : 4 < x) :
    1 ≤ Real.exp (Real.exp (Real.log x / x) * Real.log x) *
      (Real.exp (Real.log x / x) * ((1 - Real.log x) / x ^ 2 * Real.log x) +
        Real.exp (Real.log x / x) * (1 / x)) := by
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hxe : Real.exp L = x := Real.exp_log hx0
  have hL : 1 ≤ L := by
    have : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9; linarith
    have h4 : Real.exp 1 ≤ x := by linarith
    rw [← hxe] at h4
    exact Real.exp_le_exp.1 h4
  have hLpos : 0 ≤ L := by linarith
  have e1 := Real.exp_one_gt_d9
  set a := L / x with hadef
  have hax : a * x = L := by rw [hadef]; field_simp
  have ha : 0 ≤ a := by positivity
  set y := Real.exp a with hy
  have hya : 1 + a ≤ y := by have := Real.add_one_le_exp a; linarith
  -- bounds
  have b3 : Real.exp 1 * (L / 3) ≤ Real.exp (L / 3) := expbound _
  have b2 : Real.exp 1 * (L / 2) ≤ Real.exp (L / 2) := expbound _
  have c3 : Real.exp L = Real.exp (L/3) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have c2 : Real.exp L = Real.exp (L/2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e0 : 0 ≤ Real.exp 1 * (L / 3) := by positivity
  have e0' : 0 ≤ Real.exp 1 * (L / 2) := by positivity
  have p3 : (Real.exp 1 * (L / 3)) ^ 3 ≤ x := by
    rw [← hxe, c3]; exact pow_le_pow_left₀ e0 b3 3
  have p2 : (Real.exp 1 * (L / 2)) ^ 2 ≤ x := by
    rw [← hxe, c2]; exact pow_le_pow_left₀ e0' b2 2
  have q3 : L ^ 3 ≤ 7 / 5 * x := by
    have : (Real.exp 1 * (L / 3)) ^ 3 = Real.exp 1 ^ 3 / 27 * L ^ 3 := by ring
    rw [this] at p3
    have : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    nlinarith [pow_nonneg hLpos 3]
  have q2 : L ^ 2 ≤ 3 / 5 * x := by
    have : (Real.exp 1 * (L / 2)) ^ 2 = Real.exp 1 ^ 2 / 4 * L ^ 2 := by ring
    rw [this] at p2
    have : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [pow_nonneg hLpos 2]
  have h1 : a * L ^ 2 ≤ 7 / 5 := by
    have : a * L ^ 2 * x = L * L ^ 2 := by rw [← hax]; ring
    have : a * L ^ 2 * x ≤ 7 / 5 * x := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hx0
  have h2 : a * L ≤ 3 / 5 := by
    have : a * L * x = L ^ 2 := by rw [← hax]; ring
    have : a * L * x ≤ 3 / 5 * x := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hx0
  have hE : x * (1 + (y - 1) * L) ≤ Real.exp (y * L) := by
    have : y * L = L + (y - 1) * L := by ring
    rw [this, Real.exp_add, hxe]
    apply mul_le_mul_of_nonneg_left _ hx0.le
    have := Real.add_one_le_exp ((y - 1) * L)
    linarith
  have hk : 0 < 1 + (1 - L) * a := by nlinarith
  have hexp : Real.exp y.log = y := Real.exp_log (Real.exp_pos _)
  have hform : y * ((1 - L) / x ^ 2 * L) + y * (1 / x) = y / x * (1 + (1 - L) * a) := by
    rw [hadef]; field_simp; ring
  rw [hform]
  have hpos : 0 ≤ y / x * (1 + (1 - L) * a) := by positivity
  have hP := alg ha hL h1 h2
  calc (1:ℝ) ≤ (1 + a * L) * (1 + a) * (1 + a - a * L) := hP
    _ = (1 + a * L) * (1 + a) * (1 + (1 - L) * a) := by ring
    _ ≤ (1 + (y - 1) * L) * y * (1 + (1 - L) * a) := by
      apply mul_le_mul_of_nonneg_right _ hk.le
      have : a * L ≤ (y - 1) * L := by nlinarith
      have h0 : 0 ≤ 1 + a * L := by positivity
      nlinarith
    _ = x * (1 + (y - 1) * L) * (y / x * (1 + (1 - L) * a)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hE hpos


lemma hasDeriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => Real.exp (Real.exp (Real.log x / x) * Real.log x) - x)
      (Real.exp (Real.exp (Real.log x / x) * Real.log x) *
      (Real.exp (Real.log x / x) * ((1 - Real.log x) / x ^ 2 * Real.log x) +
        Real.exp (Real.log x / x) * (1 / x)) - 1) x := by
  have hl : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have h1 : HasDerivAt (fun x : ℝ => Real.log x / x) ((1 - Real.log x) / x ^ 2) x := by
    have := hl.div (hasDerivAt_id x) hx.ne'
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
  have h2 := (h1.exp).mul hl
  have h3 := (h2.exp).sub (hasDerivAt_id x)
  refine h3.congr_deriv ?_
  simp only [one_div, Pi.mul_apply]
  ring

lemma mono : MonotoneOn (fun x : ℝ => x ^ (x ^ (1 / x)) - x) (Set.Ici 4) := by
  have hcongr : Set.EqOn (fun x : ℝ => x ^ (x ^ (1 / x)) - x)
      (fun x : ℝ => Real.exp (Real.exp (Real.log x / x) * Real.log x) - x) (Set.Ici 4) := by
    intro x hx
    have hx0 : 0 < x := by have := hx.out; simp only [Set.mem_Ici] at hx; linarith
    simp only
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0]
    congr 2
    ring_nf
  refine MonotoneOn.congr ?_ hcongr.symm
  apply monotoneOn_of_deriv_nonneg (convex_Ici 4)
  · intro x hx
    have : 0 < x := by simp only [Set.mem_Ici] at hx; linarith
    exact (hasDeriv x this).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have : 0 < x := by simp only [Set.mem_Ioi] at hx; linarith
    exact (hasDeriv x this).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    simp only [Set.mem_Ioi] at hx
    rw [(hasDeriv x (by linarith)).deriv]
    linarith [deriv_ineq x hx]

lemma four : (5 : ℝ) < (4 : ℝ) ^ ((4 : ℝ) ^ ((1 : ℝ) / 4)) := by
  have h4 : ((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hy : (5 / 4 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 4) := by
    by_contra h
    push Not at h
    have hp : 0 ≤ (4 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    have := pow_le_pow_left₀ hp h 4
    rw [h4] at this; norm_num at this
  have h5 : (4 : ℝ) ^ ((5 : ℝ) / 4) ≤ (4 : ℝ) ^ ((4 : ℝ) ^ ((1 : ℝ) / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hy.le
  have h6 : ((4 : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℕ) = 1024 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hq : 0 ≤ (4 : ℝ) ^ ((5 : ℝ) / 4) := by positivity
  have : (5 : ℝ) < (4 : ℝ) ^ ((5 : ℝ) / 4) := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ hq h 4
    rw [h6] at this; norm_num at this
  linarith

end A151800

theorem OMA.solution : OMA.R_oeis_a151800_R1.H2 := by
  exact ⟨A151800.mono, A151800.four⟩

