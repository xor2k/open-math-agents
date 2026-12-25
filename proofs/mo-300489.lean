import OMAStatements.S_mo_300489

/-!
# Differential calculus over arbitrary fields: what breaks outside R and C

Source: https://mathoverflow.net/questions/300489
Credit: @Kay0k1
-/

namespace Mo300489

open Filter Topology

lemma strict_of_locConst {K : Type} [NontriviallyNormedField K] {f : K → K} {x : K}
    (h : ∀ᶠ y in 𝓝 x, f y = f x) : HasStrictDerivAt f 0 x := by
  apply (hasStrictDerivAt_const x (f x)).congr_of_eventuallyEq
  exact Filter.EventuallyEq.symm h

lemma part1 (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :
    ∃ f : ℕ → K → K, (∀ n x, HasStrictDerivAt (f n) 0 x) ∧ LinearIndependent K f := by
  classical
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
  refine ⟨fun n x => if ‖x‖ = ‖c‖ ^ n then 1 else 0, ?_, ?_⟩
  · intro n x
    apply strict_of_locConst
    by_cases hx : x = 0
    · subst hx
      have : ∀ᶠ y : K in 𝓝 0, ‖y‖ < ‖c‖ ^ n := by
        have h := Metric.ball_mem_nhds (0 : K) (pow_pos hc0 n)
        filter_upwards [h] with y hy
        simpa using hy
      filter_upwards [this] with y hy
      rw [if_neg hy.ne, if_neg]
      simpa using (pow_pos hc0 n).ne
    · have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      filter_upwards [Metric.ball_mem_nhds x hx'] with y hy
      have hlt : ‖y - x‖ < ‖x‖ := by simpa [dist_eq_norm] using hy
      have hn : ‖y‖ = ‖x‖ := by
        have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := y - x) hlt.ne'
        rw [add_sub_cancel] at h
        rw [h, max_eq_left hlt.le]
      rw [hn]
  · rw [linearIndependent_iff']
    intro s g hg i hi
    have h := congrFun hg (c ^ i)
    rw [Finset.sum_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [norm_pow] using h
    · intro j _ hji
      have : ‖c‖ ^ i ≠ ‖c‖ ^ j := by
        intro e
        exact hji ((pow_right_strictAnti₀ hc0 hc1).injective e).symm
      simp [norm_pow, this]
    · exact fun h' => absurd hi h'

section Digits

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def digit (n : ℕ) (x : ℤ_[p]) : ℕ := (x.appr (n + 1) - x.appr n) / p ^ n

lemma appr_succ (n : ℕ) (x : ℤ_[p]) : x.appr (n + 1) = x.appr n + digit p n x * p ^ n := by
  have h1 : x.appr n ≤ x.appr (n + 1) := x.appr_mono (Nat.le_succ n)
  have h2 : p ^ n ∣ x.appr (n + 1) - x.appr n := x.dvd_appr_sub_appr n (n + 1) (Nat.le_succ n)
  unfold digit
  rw [Nat.div_mul_cancel h2]
  omega

lemma digit_lt (n : ℕ) (x : ℤ_[p]) : digit p n x < p := by
  have h := x.appr_lt (n + 1)
  rw [appr_succ, pow_succ] at h
  have : digit p n x * p ^ n < p ^ n * p := lt_of_le_of_lt (Nat.le_add_left _ _) h
  rw [mul_comm (p ^ n)] at this
  exact Nat.lt_of_mul_lt_mul_right this

lemma norm_natCast_p : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p

lemma norm_digit_sub (a b : ℕ) (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    ‖((a : ℚ_[p]) - (b : ℚ_[p]))‖ = 1 := by
  have h : ((a : ℚ_[p]) - (b : ℚ_[p])) = (((a : ℤ) - b : ℤ) : ℚ_[p]) := by push_cast; ring
  rw [h]
  have hle := Padic.norm_int_le_one (p := p) ((a : ℤ) - b)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  rw [Padic.norm_intCast_lt_one_iff] at hlt
  have : ((a : ℤ) - b) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hlt
    rw [abs_lt]
    omega
  omega

noncomputable def term (x : ℤ_[p]) (n : ℕ) : ℚ_[p] := (digit p n x : ℚ_[p]) * (p : ℚ_[p]) ^ (2 * n)

lemma inv_p_lt : (p : ℝ)⁻¹ < 1 := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact inv_lt_one_of_one_lt₀ this

lemma inv_p_pos : (0 : ℝ) < (p : ℝ)⁻¹ := by
  have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  exact inv_pos.mpr this

lemma norm_pow_p (m : ℕ) : ‖(p : ℚ_[p]) ^ m‖ = ((p : ℝ)⁻¹) ^ m := by
  rw [norm_pow, norm_natCast_p]

lemma summable_term (x : ℤ_[p]) : Summable (term p x) := by
  apply Summable.of_norm_bounded (g := fun n => ((p : ℝ)⁻¹) ^ n)
  · exact summable_geometric_of_lt_one (inv_p_pos p).le (inv_p_lt p)
  · intro n
    unfold term
    rw [norm_mul, norm_pow_p]
    have h1 : ‖(digit p n x : ℚ_[p])‖ ≤ 1 := by
      have := Padic.norm_int_le_one (p := p) (digit p n x : ℤ)
      simpa using this
    calc _ ≤ 1 * ((p : ℝ)⁻¹) ^ (2 * n) := by
          apply mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_p_pos p).le _)
      _ ≤ ((p : ℝ)⁻¹) ^ n := by
          rw [one_mul]
          exact pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt p).le (by omega)

noncomputable def dval (x : ℤ_[p]) : ℚ_[p] := ∑' n, term p x n

lemma appr_eq_of_digits (x y : ℤ_[p]) (N : ℕ) (h : ∀ n < N, digit p n x = digit p n y) :
    x.appr N = y.appr N := by
  induction N with
  | zero => simp [PadicInt.appr]
  | succ N ih =>
    rw [appr_succ, appr_succ, ih (fun n hn => h n (by omega)), h N (by omega)]

lemma norm_sub_appr (x : ℤ_[p]) (n : ℕ) : ‖x - (x.appr n : ℤ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  have h := PadicInt.appr_spec n x
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at h
  simpa [zpow_neg, inv_pow] using h

lemma dval_dist (x y : ℤ_[p]) : ‖dval p x - dval p y‖ = ‖x - y‖ ^ 2 := by
  classical
  by_cases hall : ∀ n, digit p n x = digit p n y
  · have hxy : x = y := by
      have hz : ‖x - y‖ ≤ 0 := by
        have hle : ∀ n, ‖x - y‖ ≤ ((p : ℝ)⁻¹) ^ n := by
          intro n
          have e := appr_eq_of_digits p x y n (fun m _ => hall m)
          have : x - y = (x - (x.appr n : ℤ_[p])) + -(y - (y.appr n : ℤ_[p])) := by
            rw [e]; ring
          rw [this]
          refine le_trans (PadicInt.nonarchimedean _ _) (max_le (norm_sub_appr p x n) ?_)
          rw [norm_neg]
          exact norm_sub_appr p y n
        exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_p_pos p).le (inv_p_lt p)) hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
    subst hxy
    simp
  · have hex : ∃ n, digit p n x ≠ digit p n y := not_forall.mp hall
    set N := Nat.find hex with hN
    have hNne : digit p N x ≠ digit p N y := Nat.find_spec hex
    have hlow : ∀ n < N, digit p n x = digit p n y := fun n hn => not_not.mp (Nat.find_min hex hn)
    have e := appr_eq_of_digits p x y N hlow
    have hdig := norm_digit_sub p _ _ (digit_lt p N x) (digit_lt p N y) hNne
    have hxy : ‖x - y‖ = ((p : ℝ)⁻¹) ^ N := by
      set a : ℤ_[p] := ((digit p N x : ℤ_[p]) - (digit p N y : ℤ_[p])) * (p : ℤ_[p]) ^ N with ha
      set r : ℤ_[p] := (x - (x.appr (N + 1) : ℤ_[p])) + -(y - (y.appr (N + 1) : ℤ_[p])) with hr
      have hdec : x - y = a + r := by
        rw [ha, hr, appr_succ p N x, appr_succ p N y, e]
        push_cast
        ring
      have hna : ‖a‖ = ((p : ℝ)⁻¹) ^ N := by
        rw [PadicInt.norm_def, ha]
        push_cast
        rw [norm_mul, hdig, one_mul, norm_pow_p]
      have hnr : ‖r‖ ≤ ((p : ℝ)⁻¹) ^ (N + 1) := by
        refine le_trans (PadicInt.nonarchimedean _ _) (max_le (norm_sub_appr p x _) ?_)
        rw [norm_neg]
        exact norm_sub_appr p y _
      have hlt : ‖r‖ < ‖a‖ := by
        rw [hna]
        refine lt_of_le_of_lt hnr ?_
        exact pow_lt_pow_right_of_lt_one₀ (inv_p_pos p) (inv_p_lt p) (Nat.lt_succ_self N)
      rw [hdec, PadicInt.norm_add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, hna]
    have hsum : Summable (fun n => term p x n - term p y n) :=
      (summable_term p x).sub (summable_term p y)
    have hdiff : dval p x - dval p y = ∑' n, (term p x n - term p y n) :=
      ((summable_term p x).tsum_sub (summable_term p y)).symm
    have hzero : ∑ n ∈ Finset.range N, (term p x n - term p y n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      unfold term
      rw [hlow n (Finset.mem_range.mp hn), sub_self]
    have hsplit : dval p x - dval p y =
        (term p x N - term p y N) + ∑' n, (term p x (n + (N + 1)) - term p y (n + (N + 1))) := by
      rw [hdiff, ← hsum.sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ, hzero, zero_add]
    have hmain : ‖term p x N - term p y N‖ = ((p : ℝ)⁻¹) ^ (2 * N) := by
      unfold term
      rw [← sub_mul, norm_mul, hdig, one_mul, norm_pow_p]
    have htail : ‖∑' n, (term p x (n + (N + 1)) - term p y (n + (N + 1)))‖
        ≤ ((p : ℝ)⁻¹) ^ (2 * N + 1) := by
      apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg (inv_p_pos p).le _)
      intro n
      unfold term
      rw [← sub_mul, norm_mul, norm_pow_p]
      have h1 : ‖((digit p (n + (N + 1)) x : ℚ_[p]) - (digit p (n + (N + 1)) y : ℚ_[p]))‖ ≤ 1 := by
        have := Padic.norm_int_le_one (p := p)
          ((digit p (n + (N + 1)) x : ℤ) - (digit p (n + (N + 1)) y : ℤ))
        simpa using this
      calc _ ≤ 1 * ((p : ℝ)⁻¹) ^ (2 * (n + (N + 1))) := by
            apply mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_p_pos p).le _)
        _ ≤ ((p : ℝ)⁻¹) ^ (2 * N + 1) := by
            rw [one_mul]
            exact pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt p).le (by omega)
    have hlt : ‖∑' n, (term p x (n + (N + 1)) - term p y (n + (N + 1)))‖
        < ‖term p x N - term p y N‖ := by
      rw [hmain]
      refine lt_of_le_of_lt htail ?_
      exact pow_lt_pow_right_of_lt_one₀ (inv_p_pos p) (inv_p_lt p) (Nat.lt_succ_self _)
    rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
      hmain, hxy, ← pow_mul, mul_comm]

lemma part3 : ∃ F : ℚ_[p] → ℚ_[p],
      (∀ x, HasStrictDerivAt F 0 x) ∧
      Set.InjOn F {x | ‖x‖ ≤ 1} ∧
      ∀ x y : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F x - F y‖ = ‖x - y‖ ^ 2 := by
  classical
  let F : ℚ_[p] → ℚ_[p] := fun x => if h : ‖x‖ ≤ 1 then dval p ⟨x, h⟩ else 0
  have hF : ∀ x y : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F x - F y‖ = ‖x - y‖ ^ 2 := by
    intro x y hx hy
    simp only [F, dif_pos hx, dif_pos hy]
    exact dval_dist p ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨F, ?_, ?_, hF⟩
  swap
  · intro x hx y hy hxy
    have h := hF x y hx hy
    rw [hxy, sub_self, norm_zero] at h
    have : ‖x - y‖ = 0 := by
      exact pow_eq_zero_iff two_ne_zero |>.mp h.symm
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  intro x
  have hnear : ∀ z : ℚ_[p], ‖z - x‖ ≤ 1 → (‖z‖ ≤ 1 ↔ ‖x‖ ≤ 1) := by
    intro z hz
    constructor
    · intro h
      have : x = z + -(z - x) := by ring
      rw [this]
      exact le_trans (Padic.nonarchimedean _ _) (max_le h (by rwa [norm_neg]))
    · intro h
      have : z = x + (z - x) := by ring
      rw [this]
      exact le_trans (Padic.nonarchimedean _ _) (max_le h hz)
  by_cases hx : ‖x‖ ≤ 1
  swap
  · apply strict_of_locConst
    filter_upwards [Metric.closedBall_mem_nhds x one_pos] with z hz
    have hz' : ‖z - x‖ ≤ 1 := by simpa [dist_eq_norm] using hz
    have : ¬ ‖z‖ ≤ 1 := fun h => hx ((hnear z hz').mp h)
    simp only [F, dif_neg hx, dif_neg this]
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt]
  refine HasStrictFDerivAt.of_isLittleO ?_
  simp only [ContinuousLinearMap.toSpanSingleton_zero, ContinuousLinearMap.zero_apply, sub_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : (0 : ℝ) < min 1 ε := lt_min one_pos hε
  filter_upwards [Metric.closedBall_mem_nhds (x, x) hδ] with q hq
  have hq' : dist q.1 x ≤ min 1 ε ∧ dist q.2 x ≤ min 1 ε := by
    have h := Metric.mem_closedBall.mp hq
    rw [Prod.dist_eq] at h
    exact max_le_iff.mp h
  simp only [dist_eq_norm] at hq'
  have h1 : ‖q.1‖ ≤ 1 := (hnear _ (le_trans hq'.1 (min_le_left _ _))).mpr hx
  have h2 : ‖q.2‖ ≤ 1 := (hnear _ (le_trans hq'.2 (min_le_left _ _))).mpr hx
  have h12 : ‖q.1 - q.2‖ ≤ ε := by
    have : q.1 - q.2 = (q.1 - x) + -(q.2 - x) := by ring
    rw [this]
    refine le_trans (Padic.nonarchimedean _ _) (max_le (le_trans hq'.1 (min_le_right _ _)) ?_)
    rw [norm_neg]
    exact le_trans hq'.2 (min_le_right _ _)
  rw [hF _ _ h1 h2, sq]
  exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)

end Digits

end Mo300489

theorem OMA.solution : type_of% @OMA.S_mo_300489.main := by
  refine ⟨Mo300489.part1, ?_, fun p _ => Mo300489.part3 p⟩
  intro K _ f hf x y
  exact is_const_of_deriv_eq_zero (fun z => (hf z).differentiableAt) (fun z => (hf z).deriv) x y
