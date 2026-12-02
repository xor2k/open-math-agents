import OMAStatements.S_oeis_a292625

open Filter Set OMA.S_oeis_a292625
open scoped Topology

namespace OMA.OeisA292625

private theorem triangular_mul_two (n : ℕ) :
    triangular n * 2 = n * (n + 1) :=
  Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private theorem triangular_succ (n : ℕ) :
    triangular (n + 1) = triangular n + n + 1 := by
  have h₁ := triangular_mul_two n
  have h₂ := triangular_mul_two (n + 1)
  have he : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private theorem triangular_pos {n : ℕ} (hn : 1 ≤ n) : 0 < triangular n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, triangular_succ]
  omega

private theorem triangular_cast (n : ℕ) :
    (triangular n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h := triangular_mul_two n
  exact (eq_div_iff (by norm_num)).2 (by exact_mod_cast h)

private theorem base_one_le (i : ℕ) : 1 ≤ base i := by
  unfold base
  exact le_add_of_nonneg_left (by positivity)

private theorem prod_powers (n k : ℕ) (hk : 1 ≤ k) :
    (∏ i ∈ Finset.range n, (2 : ℝ) ^ (i + k)) =
      2 ^ (triangular n + (k - 1) * n) := by
  induction n with
  | zero => simp [triangular]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add, triangular_succ]
    congr 1
    have h : (k - 1) * (n + 1) = (k - 1) * n + (k - 1) := by ring
    omega

private theorem prod_base_lower (n : ℕ) :
    (2 : ℝ) ^ (triangular n + n) ≤ ∏ i ∈ Finset.range n, base i := by
  rw [← show (∏ i ∈ Finset.range n, (2 : ℝ) ^ (i + 2)) =
    2 ^ (triangular n + n) by simpa using prod_powers n 2 (by decide)]
  apply Finset.prod_le_prod
  · intro i hi
    positivity
  · intro i hi
    unfold base
    linarith

private theorem prod_base_upper (n : ℕ) :
    (∏ i ∈ Finset.range n, base i) ≤ (2 : ℝ) ^ (triangular n + 2 * n) := by
  rw [← show (∏ i ∈ Finset.range n, (2 : ℝ) ^ (i + 3)) =
    2 ^ (triangular n + 2 * n) by simpa using prod_powers n 3 (by decide)]
  apply Finset.prod_le_prod
  · intro i hi
    exact (by positivity : (0 : ℝ) ≤ 1).trans (base_one_le i)
  · intro i hi
    have h : (1 : ℝ) ≤ 2 ^ (i + 2) := one_le_pow₀ (by norm_num)
    calc
      base i ≤ (2 : ℝ) ^ (i + 2) * 2 := by unfold base; linarith
      _ = (2 : ℝ) ^ (i + 3) := by rw [← pow_succ]

private noncomputable def startMagnitude (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, base i) - 2 ^ (triangular n + n - 1)

private theorem startMagnitude_lower {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ triangular n ≤ startMagnitude n := by
  have h₁ : (2 : ℝ) ^ triangular n ≤ 2 ^ (triangular n + n - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (2 : ℝ) ^ (triangular n + n) = 2 ^ (triangular n + n - 1) * 2 := by
    rw [← pow_succ, show triangular n + n - 1 + 1 = triangular n + n by omega]
  unfold startMagnitude
  linarith [prod_base_lower n]

private theorem row_upper {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    |row n j| ≤ (2 : ℝ) ^ (triangular n + 3 * n) := by
  classical
  by_cases hj : j = 0
  · subst j
    have hpos : 0 ≤ startMagnitude n :=
      (by positivity : (0 : ℝ) ≤ 2 ^ triangular n).trans (startMagnitude_lower hn)
    calc
      |row n 0| = startMagnitude n := by
        simp only [row, if_true, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        change |startMagnitude n| = startMagnitude n
        exact abs_of_nonneg hpos
      _ ≤ ∏ i ∈ Finset.range n, base i := by
        unfold startMagnitude
        exact sub_le_self _ (by positivity)
      _ ≤ (2 : ℝ) ^ (triangular n + 2 * n) := prod_base_upper n
      _ ≤ (2 : ℝ) ^ (triangular n + 3 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  · let sets := (Finset.range n).powersetCard (n - j)
    have hcard : sets.card ≤ 2 ^ n := by
      rw [← Finset.card_range n, ← Finset.card_powerset]
      apply Finset.card_le_card
      intro s hs
      exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
    have hprod (s : Finset ℕ) : 0 ≤ ∏ i ∈ s, base i := by
      exact Finset.prod_nonneg (fun i _ => (by norm_num : (0 : ℝ) ≤ 1).trans (base_one_le i))
    have hsum : 0 ≤ ∑ s ∈ sets, ∏ i ∈ s, base i :=
      Finset.sum_nonneg (fun s _ => hprod s)
    calc
      |row n j| = ∑ s ∈ sets, ∏ i ∈ s, base i := by
        rw [row, if_neg hj, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_of_nonneg hsum
      _ ≤ ∑ _s ∈ sets, (2 : ℝ) ^ (triangular n + 2 * n) := by
        apply Finset.sum_le_sum
        intro s hs
        apply le_trans _ (prod_base_upper n)
        exact Finset.prod_le_prod_of_subset_of_one_le (Finset.mem_powersetCard.mp hs).1
          (fun i _ => (by norm_num : (0 : ℝ) ≤ 1).trans (base_one_le i))
          (fun i _ _ => base_one_le i)
      _ ≤ (2 : ℝ) ^ (triangular n + 3 * n) := by
        rw [Finset.sum_const, nsmul_eq_mul, show triangular n + 3 * n =
          n + (triangular n + 2 * n) by omega, pow_add (2 : ℝ) n (triangular n + 2 * n)]
        have hc : (sets.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hc (by positivity)

private noncomputable def height : ℝ := Real.log 2

private theorem height_pos : 0 < height := Real.log_pos (by norm_num)

private theorem abs_arsinh (x : ℝ) : |Real.arsinh x| = Real.arsinh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arsinh_nonneg_iff.mpr hx)]
  · rw [abs_of_nonpos hx, abs_of_nonpos (Real.arsinh_nonpos_iff.mpr hx), Real.arsinh_neg]

private theorem arsinh_pow_bounds (k : ℕ) :
    (k : ℝ) * height ≤ Real.arsinh (2 ^ k) ∧
      Real.arsinh (2 ^ k) ≤ ((k : ℝ) + 2) * height := by
  let x : ℝ := 2 ^ k
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hxpos : 0 < x := by linarith
  have hs : √(1 + x ^ 2) ≤ 2 * x := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (x - 1)]
  have he : x ≤ x + √(1 + x ^ 2) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hh : x + √(1 + x ^ 2) ≤ (2 : ℝ) ^ (k + 2) := by
    rw [pow_add]
    change x + √(1 + x ^ 2) ≤ x * 2 ^ 2
    linarith
  constructor
  · have h := Real.log_le_log hxpos he
    simpa [x, Real.arsinh, Real.log_pow, height] using h
  · have h := Real.log_le_log (hxpos.trans_le he) hh
    simpa [x, Real.arsinh, Real.log_pow, height, Nat.cast_add] using h

private theorem arsinh_row_upper {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    |Real.arsinh (row n j)| ≤ ((triangular n : ℝ) + 5 * n) * height := by
  rw [abs_arsinh]
  calc
    _ ≤ Real.arsinh (2 ^ (triangular n + 3 * n)) :=
      Real.arsinh_le_arsinh.mpr (row_upper hn j)
    _ ≤ (((triangular n + 3 * n : ℕ) : ℝ) + 2) * height :=
      (arsinh_pow_bounds _).2
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ height_pos.le
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      linarith

private theorem arsinh_start_lower {n : ℕ} (hn : 1 ≤ n) :
    (triangular n : ℝ) * height ≤ Real.arsinh (startMagnitude n) :=
  (arsinh_pow_bounds _).1.trans (Real.arsinh_le_arsinh.mpr (startMagnitude_lower hn))

private theorem triangular_pred {n : ℕ} (hn : 1 ≤ n) :
    triangular n = triangular (n - 1) + n := by
  have h := triangular_succ (n - 1)
  rw [show n - 1 + 1 = n by omega] at h
  omega

private theorem triangular_mono : Monotone triangular :=
  monotone_nat_of_le_succ (fun n => by rw [triangular_succ]; omega)

private noncomputable def scale (m : ℕ) : ℝ := (m : ℝ) / triangular m

private theorem scale_nonneg (m : ℕ) : 0 ≤ scale m := by
  unfold scale
  positivity

private theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h := ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
    htop).const_mul 2
  simp only [Function.comp_def, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hp : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold scale
  rw [triangular_cast]
  field_simp

private theorem cloud_bounds {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : p ∈ cloud m) :
    p.1 ≤ 1 ∧ |p.2| ≤ height * p.1 + (6 * height) * scale m := by
  obtain ⟨n, j, hn, hnm, hj, rfl⟩ := hp
  have ht := triangular_pred hn
  have htm : (0 : ℝ) < triangular m := by exact_mod_cast triangular_pos hm
  have hmono := triangular_mono hnm
  have hx : triangular (n - 1) + j + 1 ≤ triangular m := by omega
  have hy : triangular n + 5 * n ≤ triangular (n - 1) + j + 1 + 6 * m := by omega
  have hx' : (triangular (n - 1) : ℝ) + j + 1 ≤ triangular m := by exact_mod_cast hx
  have hy' : (triangular n : ℝ) + 5 * n ≤
      (triangular (n - 1) : ℝ) + j + 1 + 6 * m := by exact_mod_cast hy
  constructor
  · exact (div_le_one htm).mpr hx'
  · change |Real.arsinh (row n j) / triangular m| ≤
      height * (((triangular (n - 1) : ℝ) + j + 1) / triangular m) + (6 * height) * scale m
    rw [abs_div, abs_of_pos htm]
    calc
      _ ≤ (((triangular n : ℝ) + 5 * n) * height) / triangular m :=
        div_le_div_of_nonneg_right (arsinh_row_upper hn j) htm.le
      _ ≤ (((triangular (n - 1) : ℝ) + j + 1 + 6 * m) * height) / triangular m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy' height_pos.le) htm.le
      _ = _ := by unfold scale; ring

private theorem origin_dist {m : ℕ} (hm : 1 ≤ m) :
    dist (point m 1 0) (0, 0) ≤ (6 * height + 1) * scale m := by
  have htm : (0 : ℝ) < triangular m := by exact_mod_cast triangular_pos hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · have hzero : triangular (1 - 1) = 0 := rfl
    simp only [point, hzero, Nat.cast_zero, add_zero, zero_add, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ scale m := div_le_div_of_nonneg_right hm' htm.le
      _ ≤ (6 * height + 1) * scale m := by
        have h := mul_nonneg height_pos.le (scale_nonneg m)
        linarith
  · change |Real.arsinh (row 1 0) / triangular m - 0| ≤ _
    rw [sub_zero, abs_div, abs_of_pos htm]
    have h : |Real.arsinh (row 1 0)| ≤ 6 * height := by
      have h := arsinh_row_upper (n := 1) (by decide) 0
      norm_num [triangular] at h
      exact h
    calc
      _ ≤ (6 * height) / triangular m := div_le_div_of_nonneg_right h htm.le
      _ ≤ ((6 * height + 1) * m) / triangular m := by
        apply div_le_div_of_nonneg_right _ htm.le
        nlinarith [mul_nonneg height_pos.le (sub_nonneg.mpr hm')]
      _ = _ := by unfold scale; ring

private theorem start_dist {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hsign : (-1 : ℝ) ^ (m + 1) = s) :
    dist (point m m 0) (1, s * height) ≤ (6 * height + 1) * scale m := by
  have htm : (0 : ℝ) < triangular m := by exact_mod_cast triangular_pos hm
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hstart : row m 0 = s * startMagnitude m := by simp [row, startMagnitude, hsign]
  have hsign' : Real.arsinh (row m 0) = s * Real.arsinh (startMagnitude m) := by
    rw [hstart]
    rcases hs with rfl | rfl <;> simp [Real.arsinh_neg]
  have hlo := arsinh_start_lower hm
  have hia : 0 ≤ Real.arsinh (startMagnitude m) :=
    (mul_nonneg htm.le height_pos.le).trans hlo
  have hhi := arsinh_row_upper hm 0
  rw [hsign', abs_mul, hsabs, one_mul, abs_of_nonneg hia] at hhi
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · have hp : (triangular m : ℝ) = (triangular (m - 1) : ℝ) + m := by
      exact_mod_cast triangular_pred hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [point, Nat.cast_zero, add_zero]
    rw [div_sub' htm.ne', mul_one]
    have hnum : (triangular (m - 1) : ℝ) + 1 - triangular m = 1 - m := by linarith
    rw [hnum, abs_div, abs_of_pos htm, abs_of_nonpos (sub_nonpos.mpr hm')]
    calc
      _ ≤ scale m := div_le_div_of_nonneg_right (by linarith) htm.le
      _ ≤ (6 * height + 1) * scale m := by
        have h := mul_nonneg height_pos.le (scale_nonneg m)
        linarith
  · change |Real.arsinh (row m 0) / triangular m - s * height| ≤ _
    have hdiff : 0 ≤ Real.arsinh (startMagnitude m) / triangular m - height :=
      sub_nonneg.mpr ((le_div_iff₀ htm).mpr (by simpa [mul_comm] using hlo))
    rw [hsign', mul_div_assoc, ← mul_sub, abs_mul, hsabs, one_mul, abs_of_nonneg hdiff]
    calc
      _ ≤ (((triangular m : ℝ) + 5 * m) * height) / triangular m - height :=
        sub_le_sub_right (div_le_div_of_nonneg_right hhi htm.le) _
      _ = (5 * height) * scale m := by unfold scale; field_simp; ring
      _ ≤ (6 * height + 1) * scale m := by
        have h := mul_nonneg height_pos.le (scale_nonneg m)
        nlinarith only [h, scale_nonneg m]

private theorem isClosed_sector (c u : ℝ × ℝ) (r : ℝ) : IsClosed (sector c u r) := by
  have hx : Continuous (axisX c u) := by unfold axisX; fun_prop
  have hy : Continuous (axisY c u) := by unfold axisY; fun_prop
  exact (isClosed_le continuous_const hx).inter
    ((isClosed_le hy.abs (continuous_const.mul hx)).inter
      (isClosed_le ((hx.pow 2).add (hy.pow 2)) continuous_const))

private theorem sector_of_approximated
    {c u : ℝ × ℝ} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ p ∈ cloud m, ∃ q ∈ sector c u r, dist p q < ε)
    {q : ℝ × ℝ} {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {p : ℕ → ℝ × ℝ} (hp : Tendsto p atTop (𝓝 q))
    (hmem : ∀ᶠ k in atTop, p k ∈ cloud (M k)) :
    q ∈ sector c u r := by
  rw [← (isClosed_sector c u r).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hh := hM.eventually (h (ε / 2) (half_pos hε))
  have hc := (Metric.tendsto_nhds.mp hp) (ε / 2) (half_pos hε)
  obtain ⟨k, hk, hkp, hkq⟩ := (hh.and (hmem.and hc)).exists
  obtain ⟨b, hb, hbp⟩ := hk _ hkp
  refine ⟨b, hb, (dist_triangle q (p k) b).trans_lt ?_⟩
  rw [dist_comm q (p k)]
  linarith

private theorem tendsto_of_scale_dist {q : ℝ × ℝ}
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {p : ℕ → ℝ × ℝ}
    (h : ∀ᶠ k in atTop, dist (p k) q ≤ (6 * height + 1) * scale (M k)) :
    Tendsto p atTop (𝓝 q) := by
  have hg := (scale_tendsto.const_mul (6 * height + 1)).comp hM
  simp only [mul_zero] at hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h, (Metric.tendsto_nhds.mp hg) ε hε] with k hk he
  rw [Real.dist_eq, sub_zero] at he
  exact hk.trans_lt ((le_abs_self _).trans_lt he)

private theorem sector_bounds {c u : ℝ × ℝ} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ q ∈ sector c u r, ∃ p ∈ cloud m, dist q p < ε)
    {q : ℝ × ℝ} (hq : q ∈ sector c u r) :
    q.1 ≤ 1 ∧ |q.2| ≤ height * q.1 := by
  have nearby (δ : ℝ) (hδ : 0 < δ) :
      ∃ p : ℝ × ℝ, p.1 ≤ 1 ∧ |p.2| ≤ height * p.1 + δ ∧
        |q.1 - p.1| < δ ∧ |q.2 - p.2| < δ := by
    have hscale := scale_tendsto.const_mul (6 * height)
    simp only [mul_zero] at hscale
    have hsmall := (Metric.tendsto_nhds.mp hscale) δ hδ
    obtain ⟨m, hm, he, ha⟩ := ((eventually_ge_atTop 1).and
      (hsmall.and (h δ hδ))).exists
    obtain ⟨p, hp, hd⟩ := ha q hq
    have hb := cloud_bounds hm hp
    rw [Real.dist_eq, sub_zero] at he
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
    exact ⟨p, hb.1, hb.2.trans (add_le_add_right ((le_abs_self _).trans he.le) _), hd⟩
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨p, hx, _, hd, _⟩ := nearby ε hε
    have hxp := (le_abs_self (q.1 - p.1)).trans hd.le
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (height + 2)
    have hδ : 0 < δ := div_pos hε (by linarith [height_pos])
    have hδε : δ * (height + 2) = ε := by
      exact div_mul_cancel₀ _ (by linarith [height_pos])
    obtain ⟨p, _, hy, hxδ, hyδ⟩ := nearby δ hδ
    have hx : p.1 ≤ q.1 + δ := by have := (neg_abs_le (q.1 - p.1)); linarith
    have hmul := mul_le_mul_of_nonneg_left hx height_pos.le
    have habs : |q.2| ≤ |q.2 - p.2| + |p.2| := by
      simpa using abs_add_le (q.2 - p.2) p.2
    linarith

/-- Each of the three supporting lines of the triangle requires its own straight edge. -/
private theorem sector_cannot_fit {c u : ℝ × ℝ} {r : ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hbound : ∀ p ∈ sector c u r, p.1 ≤ 1 ∧ |p.2| ≤ height * p.1)
    (h0 : (0, 0) ∈ sector c u r) (hplus : (1, height) ∈ sector c u r)
    (hminus : (1, -height) ∈ sector c u r) : False := by
  let t := Real.tan (Real.pi / 9)
  have ht : 0 < t :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  let A (p : ℝ × ℝ) : ℝ := t * axisX c u p - axisY c u p
  let B (p : ℝ × ℝ) : ℝ := t * axisX c u p + axisY c u p
  let D (p : ℝ × ℝ) : ℝ := (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2
  have hD (p : ℝ × ℝ) : axisX c u p ^ 2 + axisY c u p ^ 2 = D p := by
    calc
      _ = (u.1 ^ 2 + u.2 ^ 2) * D p := by dsimp [D, axisX, axisY]; ring
      _ = _ := by rw [hu, one_mul]
  have hmem (p : ℝ × ℝ) : p ∈ sector c u r ↔ 0 ≤ A p ∧ 0 ≤ B p ∧ D p ≤ r ^ 2 := by
    change (0 ≤ axisX c u p ∧ |axisY c u p| ≤ t * axisX c u p ∧
      axisX c u p ^ 2 + axisY c u p ^ 2 ≤ r ^ 2) ↔ _
    rw [hD, abs_le]
    dsimp [A, B]
    constructor
    · rintro ⟨_, ⟨h₁, h₂⟩, h₃⟩
      exact ⟨by linarith, by linarith, h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      have hx : 0 ≤ axisX c u p := by
        by_contra! h
        have hneg := mul_neg_of_pos_of_neg ht h
        linarith
      exact ⟨hx, ⟨by linarith, by linarith⟩, h₃⟩
  have hA : Continuous A := by dsimp [A, axisX, axisY]; fun_prop
  have hB : Continuous B := by dsimp [B, axisX, axisY]; fun_prop
  have hDc : Continuous D := by dsimp [D]; fun_prop
  let mid (p q : ℝ × ℝ) : ℝ × ℝ := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  -- A midpoint of distinct disk points is strictly inside the disk.
  -- If an outward perturbation leaves the sector, one linear constraint is tight.
  have edge {p q : ℝ × ℝ} (hp : p ∈ sector c u r) (hq : q ∈ sector c u r) (hpq : p ≠ q)
      {f : ℝ → ℝ × ℝ} (hf : Continuous f) (hf0 : f 0 = mid p q)
      (hout : ∀ s : ℝ, 0 < s → f s ∉ sector c u r) :
      (A p = 0 ∧ A q = 0) ∨ (B p = 0 ∧ B q = 0) := by
    obtain ⟨hpA, hpB, hpD⟩ := (hmem p).mp hp
    obtain ⟨hqA, hqB, hqD⟩ := (hmem q).mp hq
    have hsep : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
      by_cases h : p.1 = q.1
      · have h' : p.2 ≠ q.2 := fun hh => hpq (Prod.ext h hh)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    have hdm : D (mid p q) < r ^ 2 := by
      dsimp [D, mid] at hpD hqD ⊢
      nlinarith only [hpD, hqD, hsep]
    have hlin : A (mid p q) ≤ 0 ∨ B (mid p q) ≤ 0 := by
      by_contra! hstrict
      have hopen : IsOpen {s : ℝ | (0 < A (f s) ∧ 0 < B (f s)) ∧ D (f s) < r ^ 2} :=
        ((isOpen_lt continuous_const (hA.comp hf)).inter
          (isOpen_lt continuous_const (hB.comp hf))).inter
          (isOpen_lt (hDc.comp hf) continuous_const)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0
        (by simpa only [Set.mem_ofPred_eq, hf0] using And.intro hstrict hdm)
      have hh : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      have h := hball hh
      exact hout _ (half_pos hε) ((hmem _).mpr ⟨h.1.1.le, h.1.2.le, h.2.le⟩)
    rcases hlin with h | h
    · have hmid : A (mid p q) = (A p + A q) / 2 := by
        dsimp [A, mid, axisX, axisY]
        ring
      exact Or.inl ⟨by linarith, by linarith⟩
    · have hmid : B (mid p q) = (B p + B q) / 2 := by
        dsimp [B, mid, axisX, axisY]
        ring
      exact Or.inr ⟨by linarith, by linarith⟩
  have ep := edge h0 hplus (by simp) (f := fun s => (1 / 2, height / 2 + s))
    (by fun_prop) (by simp [mid]) (by
      intro s hs hp
      have h := (le_abs_self _).trans (hbound _ hp).2
      change height / 2 + s ≤ height * (1 / 2) at h
      linarith)
  have em := edge h0 hminus (by simp) (f := fun s => (1 / 2, -height / 2 - s))
    (by fun_prop) (by simp [mid]) (by
      intro s hs hp
      have h := (neg_le_abs _).trans (hbound _ hp).2
      change -(-height / 2 - s) ≤ height * (1 / 2) at h
      linarith)
  have ev := edge hplus hminus (by
    intro he
    have h := congrArg Prod.snd he
    change height = -height at h
    linarith [height_pos])
    (f := fun s => (1 + s, 0)) (by fun_prop) (by norm_num [mid]) (by
      intro s hs hp
      have h := (hbound _ hp).1
      change 1 + s ≤ 1 at h
      linarith)
  have noThree (F : ℝ × ℝ → ℝ) (a b : ℝ)
      (hF : ∀ p : ℝ × ℝ, F p = a * (p.1 - c.1) + b * (p.2 - c.2))
      (hval : F (c.1 + u.1, c.2 + u.2) = t) :
      ¬ (F (0, 0) = 0 ∧ F (1, height) = 0 ∧ F (1, -height) = 0) := by
    rintro ⟨h₀, h₁, h₂⟩
    rw [hF] at h₀ h₁ h₂ hval
    dsimp at h₀ h₁ h₂
    have hb : b * height = 0 := by linarith only [h₁, h₂]
    have hb₀ : b = 0 := (mul_eq_zero.mp hb).resolve_right height_pos.ne'
    rw [hb₀, zero_mul, add_zero] at h₀ h₁
    have ha₀ : a = 0 := by linarith only [h₀, h₁]
    rw [ha₀, hb₀, zero_mul, zero_mul, zero_add] at hval
    exact ht.ne' hval.symm
  have hnoA := noThree A (t * u.1 + u.2) (t * u.2 - u.1)
    (fun p => by dsimp [A, axisX, axisY]; ring) (by
      dsimp [A, axisX, axisY]
      calc _ = t * (u.1 ^ 2 + u.2 ^ 2) := by ring
           _ = t := by rw [hu, mul_one])
  have hnoB := noThree B (t * u.1 - u.2) (t * u.2 + u.1)
    (fun p => by dsimp [B, axisX, axisY]; ring) (by
      dsimp [B, axisX, axisY]
      calc _ = t * (u.1 ^ 2 + u.2 ^ 2) := by ring
           _ = t := by rw [hu, mul_one])
  tauto

end OMA.OeisA292625

open OMA.OeisA292625

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a292625.main) := by
  rintro ⟨c, u, r, hu, _, h⟩
  have ha (ε : ℝ) (hε : 0 < ε) :=
    (h ε hε).mono (fun _ hm => hm.1)
  have hb (ε : ℝ) (hε : 0 < ε) :=
    (h ε hε).mono (fun _ hm => hm.2)
  apply sector_cannot_fit hu (fun _ hp => sector_bounds hb hp)
  · apply sector_of_approximated ha (M := id) tendsto_id (p := fun m => point m 1 0)
    · apply tendsto_of_scale_dist tendsto_id
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm using origin_dist hm
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      exact ⟨1, 0, by decide, hm, by decide, rfl⟩
  · let M (k : ℕ) := 2 * k + 1
    have hM : Tendsto M atTop atTop :=
      tendsto_atTop_mono (fun k => by dsimp [M]; omega) tendsto_id
    apply sector_of_approximated ha hM (p := fun k => point (M k) (M k) 0)
    · apply tendsto_of_scale_dist hM
      apply Eventually.of_forall
      intro k
      have hs : Even (M k + 1) := ⟨k + 1, by dsimp [M]; omega⟩
      simpa only [one_mul] using
        start_dist (m := M k) (by dsimp [M]; omega) (Or.inl rfl) hs.neg_one_pow
    · apply Eventually.of_forall
      intro k
      exact ⟨M k, 0, by dsimp [M]; omega, le_rfl, by dsimp [M]; omega, rfl⟩
  · let M (k : ℕ) := 2 * k + 2
    have hM : Tendsto M atTop atTop :=
      tendsto_atTop_mono (fun k => by dsimp [M]; omega) tendsto_id
    apply sector_of_approximated ha hM (p := fun k => point (M k) (M k) 0)
    · apply tendsto_of_scale_dist hM
      apply Eventually.of_forall
      intro k
      have hs : Odd (M k + 1) := ⟨k + 1, by dsimp [M]; omega⟩
      simpa only [neg_one_mul] using
        start_dist (m := M k) (by dsimp [M]; omega) (Or.inr rfl) hs.neg_one_pow
    · apply Eventually.of_forall
      intro k
      exact ⟨M k, 0, by dsimp [M]; omega, le_rfl, by dsimp [M]; omega, rfl⟩
