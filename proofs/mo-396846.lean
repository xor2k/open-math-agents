import OMAStatements.S_mo_396846

namespace OMA.P_mo_396846

open OMA.S_mo_396846

private noncomputable abbrev growth (b d t : ℝ) : ℝ := Real.exp ((b - d) * t)
private noncomputable abbrev denom (b d t z : ℝ) : ℝ := 1 + b * clock b d t * (1 - z)

private lemma exp_eq_clock (b d t : ℝ) :
    Real.exp ((b - d) * t) = 1 + (b - d) * clock b d t := by
  by_cases h : b = d
  · simp [clock, h]
  · have hr := sub_ne_zero.mpr h
    rw [clock, if_neg h]
    field_simp [hr]
    ring

private lemma exp_add_time (b d t s : ℝ) : growth b d (t + s) = growth b d t * growth b d s := by
  dsimp only [growth]
  rw [mul_add, Real.exp_add]

private lemma clock_zero (b d : ℝ) : clock b d 0 = 0 := by
  simp [clock]

private lemma clock_nonneg {b d t : ℝ} (ht : 0 ≤ t) : 0 ≤ clock b d t := by
  rcases lt_trichotomy b d with h | rfl | h
  · rw [clock, if_neg h.ne]
    have hr := sub_neg.mpr h
    apply div_nonneg_of_nonpos _ hr.le
    exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr.le ht))
  · simpa [clock] using ht
  · rw [clock, if_neg h.ne']
    have hr := sub_pos.mpr h
    apply div_nonneg _ hr.le
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hr.le ht))

private lemma denom_pos {b d t z : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hz : z < 1) :
    0 < denom b d t z := by
  have hu := clock_nonneg (b := b) (d := d) ht
  have hy : 0 < 1 - z := sub_pos.mpr hz
  dsimp only [denom]
  positivity

private lemma clock_add (b d t s : ℝ) :
    clock b d (t + s) = clock b d s + growth b d s * clock b d t := by
  by_cases h : b = d
  · simp [clock, growth, h, add_comm]
  · have hr := sub_ne_zero.mpr h
    simp only [clock, if_neg h]
    change (growth b d (t + s) - 1) / (b - d) =
      (growth b d s - 1) / (b - d) + growth b d s * ((growth b d t - 1) / (b - d))
    rw [exp_add_time]
    field_simp [hr]
    ring

private lemma flow_add {b d t s z : ℝ} (hb : 0 < b) (hs : 0 ≤ s)
    (hz : z < 1) : flow b d (t + s) z = flow b d t (flow b d s z) := by
  have hDs := (denom_pos (d := d) hb hs hz).ne'
  have hy : 1 - flow b d s z = growth b d s * (1 - z) / denom b d s z := by
    unfold flow
    ring
  let ds := denom b d s z
  change ds ≠ 0 at hDs
  change 1 - flow b d s z = growth b d s * (1 - z) / ds at hy
  have hD : denom b d t (flow b d s z) = denom b d (t + s) z / ds := by
    change 1 + b * clock b d t * (1 - flow b d s z) =
      (1 + b * clock b d (t + s) * (1 - z)) / ds
    rw [hy, clock_add]
    field_simp [hDs]
    dsimp only [ds, denom]
    ring
  change 1 - growth b d (t + s) * (1 - z) / denom b d (t + s) z =
    1 - growth b d t * (1 - flow b d s z) / denom b d t (flow b d s z)
  rw [exp_add_time, hy, hD]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ hDs]
  ring

private lemma exp_time_deriv (b d t : ℝ) :
    HasDerivAt (growth b d) (growth b d t * (b - d)) t := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (b - d)).exp

private lemma clock_deriv (b d t : ℝ) :
    HasDerivAt (fun x => clock b d x) (growth b d t) t := by
  by_cases h : b = d
  · subst d
    simpa [clock, growth] using hasDerivAt_id' t
  · have hr := sub_ne_zero.mpr h
    simpa [clock, growth, h, hr] using ((exp_time_deriv b d t).sub_const 1).div_const (b - d)

private lemma flow_space_deriv {b d t z : ℝ} (hD : denom b d t z ≠ 0) :
    HasDerivAt (flow b d t) (growth b d t / denom b d t z ^ 2) z := by
  have hy : HasDerivAt (fun w : ℝ => 1 - w) (-1) z :=
    (hasDerivAt_id z).const_sub 1
  have hd := (hy.const_mul (b * clock b d t)).const_add 1
  refine ((hy.const_mul (growth b d t)).div hd hD |>.const_sub 1).congr_deriv ?_
  dsimp only [growth, denom]
  ring

private lemma flow_time_deriv {b d t z : ℝ} (hD : denom b d t z ≠ 0) :
    HasDerivAt (fun x => flow b d x z)
      ((1 - z) * (d - b * z) * (growth b d t / denom b d t z ^ 2)) t := by
  have hd := (((clock_deriv b d t).const_mul b).mul_const (1 - z)).const_add 1
  refine (((exp_time_deriv b d t).mul_const (1 - z)).div hd hD |>.const_sub 1).congr_deriv ?_
  dsimp only [growth, denom]
  rw [exp_eq_clock]
  ring

private lemma col_time_deriv {b d t z : ℝ} (l : ℝ) (j : ℕ) (hD : denom b d t z ≠ 0) :
    HasDerivAt (fun x => col b d l j x z)
      ((1 - z) * (d - b * z) * deriv (fun w => col b d l j t w) z -
        l * col b d l j t z) t := by
  have hspace := ((flow_space_deriv hD).pow j).const_mul (Real.exp (-l * t))
  have hweight := ((hasDerivAt_id t).const_mul (-l)).exp
  rw [show deriv (fun w => col b d l j t w) z = _ from hspace.deriv]
  refine (hweight.mul ((flow_time_deriv hD).pow j)).congr_deriv ?_
  unfold col
  simp only [Pi.pow_apply, id_eq]
  ring

private noncomputable def coefficient (q : ℝ) (k i : ℕ) : ℝ :=
  if k = 0 then if i = 0 then 1 else 0 else
    if k ≤ i then ((i - 1).choose (k - 1) : ℝ) * q ^ (i - k) else 0

-- Positive powers of the geometric generating function have support starting at k.
private lemma coefficient_hasSum (q z : ℝ) (hqz : ‖q * z‖ < 1) (k : ℕ) :
    HasSum (fun i => coefficient q k i * z ^ i) ((z / (1 - q * z)) ^ k) := by
  cases k with
  | zero =>
    simp only [pow_zero]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun ?_
    intro i
    by_cases hi : i = 0 <;> simp [coefficient, hi]
  | succ k =>
    rw [← hasSum_nat_add_iff' (k + 1)]
    have hprefix : ∑ i ∈ Finset.range (k + 1), coefficient q (k + 1) i * z ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hki := (Finset.mem_range.mp hi).not_ge
      simp [coefficient, hki]
    rw [hprefix, sub_zero, div_pow]
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hqz).mul_left (z ^ (k + 1))
    rw [mul_one_div] at h
    refine h.congr_fun ?_
    intro n
    have hkn : k + 1 ≤ n + (k + 1) := by omega
    simp only [coefficient, Nat.succ_ne_zero, if_false, if_pos hkn,
      show n + (k + 1) - 1 = n + k by omega, Nat.add_sub_cancel,
      mul_pow, pow_add]
    ring

private lemma flow_expansion {b d t z : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hz : z < 1) :
    let u := clock b d t
    let a := d * u / (1 + b * u)
    let q := b * u / (1 + b * u)
    let h := growth b d t / (1 + b * u) ^ 2
    flow b d t z = a + h * (z / (1 - q * z)) := by
  dsimp only
  have hD := (denom_pos (d := d) hb ht hz).ne'
  have hu := clock_nonneg (b := b) (d := d) ht
  have hC : 1 + b * clock b d t ≠ 0 := by positivity
  have hR : 1 - b * clock b d t / (1 + b * clock b d t) * z =
      denom b d t z / (1 + b * clock b d t) := by
    dsimp only [denom]
    field_simp [hC]
    ring
  change 1 - growth b d t * (1 - z) / denom b d t z = _
  rw [hR]
  dsimp only [denom, growth] at hD ⊢
  rw [exp_eq_clock]
  field_simp [hC, hD]
  ring

private lemma entries_hasSum {b d t z : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hz : 0 < z) (hz' : z < 1) (l : ℝ) (j : ℕ) :
    HasSum (fun i => entry b d l t i j * z ^ i) (col b d l j t z) := by
  let u := clock b d t
  let a := d * u / (1 + b * u)
  let q := b * u / (1 + b * u)
  let h := growth b d t / (1 + b * u) ^ 2
  let r := z / (1 - q * z)
  have hu : 0 ≤ u := clock_nonneg ht
  have hbu := mul_nonneg hb.le hu
  have hC : 0 < 1 + b * u := by positivity
  have hq : 0 ≤ q := div_nonneg hbu hC.le
  have hq' : q < 1 := (div_lt_one hC).2 (by linarith)
  have hqz : ‖q * z‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq hz.le)]
    calc
      q * z ≤ q * 1 := mul_le_mul_of_nonneg_left hz'.le hq
      _ < 1 := by simpa using hq'
  have hsum : HasSum
      (fun i => ∑ k ∈ Finset.range (j + 1),
        (j.choose k : ℝ) * a ^ (j - k) * h ^ k * (coefficient q k i * z ^ i))
      (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * a ^ (j - k) * h ^ k * r ^ k) :=
    hasSum_sum (fun k _ => (coefficient_hasSum q z hqz k).mul_left
      ((j.choose k : ℝ) * a ^ (j - k) * h ^ k))
  have hbinom : (a + h * r) ^ j =
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * a ^ (j - k) * h ^ k * r ^ k := by
    rw [add_comm a, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  have hflow : flow b d t z = a + h * r := flow_expansion hb ht hz'
  unfold col
  rw [hflow, hbinom]
  refine (hsum.mul_left (Real.exp (-l * t))).congr_fun ?_
  intro i
  change Real.exp (-l * t) *
      (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * a ^ (j - k) * h ^ k *
        coefficient q k i) * z ^ i = _
  rw [mul_assoc, Finset.sum_mul]
  simp only [mul_assoc]

end OMA.P_mo_396846

theorem OMA.solution : type_of% @OMA.S_mo_396846.main := by
  open OMA.S_mo_396846 OMA.P_mo_396846 in
  intro b d l hb _ j s t z hs ht hz hz'
  exact ⟨entries_hasSum hb ht hz hz' l j,
    by simp [col, flow, clock_zero],
    flow_add hb hs hz',
    col_time_deriv l j (denom_pos hb ht hz').ne'⟩
