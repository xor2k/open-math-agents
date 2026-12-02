import OMAStatements.S_mo_322505

open MeasureTheory Finset OMA.S_mo_322505
open scoped BigOperators

private theorem reciprocal_exp_le {x y d : ℝ} (hd : 0 ≤ d) (hyx : y ≤ d + x) :
    1 / (1 + Real.exp x) ≤ Real.exp d * (1 / (1 + Real.exp y)) := by
  have hx : 0 < 1 + Real.exp x := by positivity
  have hy : 0 < 1 + Real.exp y := by positivity
  have h₁ : 1 ≤ Real.exp d := by simpa using Real.exp_le_exp.mpr hd
  have h₂ : Real.exp y ≤ Real.exp d * Real.exp x := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hyx
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ hx hy).2
  rw [one_mul, mul_add, mul_one]
  exact add_le_add h₁ h₂

private theorem likelihood_bounds (b : Bool) (x y d : ℝ) (hd : 0 ≤ d) (hxy : |x - y| ≤ d) :
    0 < likelihood b x ∧ likelihood b x ≤ 1 ∧
      likelihood b x ≤ Real.exp d * likelihood b y ∧
      likelihood b y ≤ Real.exp d * likelihood b x := by
  have bounds (s t : ℝ) (hst : |s - t| ≤ d) :
      0 < 1 / (1 + Real.exp s) ∧ 1 / (1 + Real.exp s) ≤ 1 ∧
        1 / (1 + Real.exp s) ≤ Real.exp d * (1 / (1 + Real.exp t)) ∧
        1 / (1 + Real.exp t) ≤ Real.exp d * (1 / (1 + Real.exp s)) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hst
    refine ⟨by positivity, ?_, reciprocal_exp_le hd (by linarith),
      reciprocal_exp_le hd (by linarith)⟩
    exact (div_le_iff₀ (by positivity)).2 (by linarith [Real.exp_pos s])
  cases b
  · simpa [likelihood] using bounds x y hxy
  · have hneg : -x - -y = -(x - y) := by ring
    simpa [likelihood] using bounds (-x) (-y) (by rwa [hneg, abs_neg])

private theorem accumulated_sum (δ : ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), δ * ((i : ℝ) + 1)) = accumulatedError δ n := by
  induction n with
  | zero => simp [accumulatedError]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [accumulatedError, Nat.cast_succ]
    ring

private theorem overflow_bound (retained lost x y overflow : ℝ)
    (hr : 0 < retained) (hl : 0 ≤ lost) (hlo : lost ≤ overflow)
    (hx : 0 ≤ x) (hxr : x ≤ retained) (hy : 0 ≤ y) (hyl : y ≤ lost) :
    |(x + y) / (retained + lost) - x / retained| ≤ overflow / (retained + overflow) := by
  have hs : 0 < retained + lost := by linarith
  have ho : 0 < retained + overflow := by linarith
  have hx₀ : 0 ≤ (x / retained) * lost := mul_nonneg (div_nonneg hx hr.le) hl
  have hx₁ : (x / retained) * lost ≤ lost := by
    have h : x / retained ≤ 1 := (div_le_iff₀ hr).2 (by simpa using hxr)
    simpa using mul_le_mul_of_nonneg_right h hl
  have hdiff : (x + y) / (retained + lost) - x / retained =
      (y - (x / retained) * lost) / (retained + lost) := by
    field_simp [hr.ne', hs.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hs]
  calc
    _ ≤ lost / (retained + lost) :=
      div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hs.le
    _ ≤ overflow / (retained + overflow) := by
      apply (div_le_div_iff₀ hs ho).2
      nlinarith only [mul_le_mul_of_nonneg_right hlo hr.le]

-- Comparing the posterior odds bounds the difference of the two means.
private theorem gap_of_odds {p q h : ℝ} (hh : 1 ≤ h) (hp : p ≤ 1) (hq : 0 ≤ q)
    (hodds : p * (1 - q) ≤ h ^ 2 * (q * (1 - p))) :
    p - q ≤ (h - 1) / (h + 1) := by
  have hd : p - q ≤ 1 := by linarith
  have hhpos : 0 < h + 1 := by linarith
  have hsecond : 0 < (h + 1) - (h - 1) * (p - q) := by
    have hmul := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hh)
    linarith only [hmul]
  have hprod : 0 ≤ ((h - 1) - (h + 1) * (p - q)) * ((h + 1) - (h - 1) * (p - q)) := by
    calc
      0 ≤ 4 * (h ^ 2 * (q * (1 - p)) - p * (1 - q)) + (h - 1) * (h + 1) * (q - (1 - p)) ^ 2 :=
        add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hodds))
          (mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) hhpos.le) (sq_nonneg _))
      _ = _ := by ring
  apply (le_div_iff₀ hhpos).2
  rw [mul_comm]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod hsecond)

private theorem normalized_gap_le {A B X Y h : ℝ} (hh : 1 ≤ h) (hA : 0 < A) (hB : 0 < B)
    (hX : X ≤ A) (hY : 0 ≤ Y) (hYB : Y ≤ B)
    (hXY : X ≤ h * Y) (hcompl : B - Y ≤ h * (A - X)) :
    X / A - Y / B ≤ (h - 1) / (h + 1) := by
  apply gap_of_odds hh ((div_le_one hA).2 hX) (div_nonneg hY hB.le)
  have hnum : X * (B - Y) ≤ h ^ 2 * (Y * (A - X)) := by
    calc
      _ ≤ (h * Y) * (h * (A - X)) :=
        mul_le_mul hXY hcompl (sub_nonneg.mpr hYB) (mul_nonneg (by linarith) hY)
      _ = _ := by ring
  have hcompA : 1 - X / A = (A - X) / A := by rw [sub_div, div_self hA.ne']
  have hcompB : 1 - Y / B = (B - Y) / B := by rw [sub_div, div_self hB.ne']
  rw [hcompA, hcompB, div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc, mul_comm B A]
  exact div_le_div_of_nonneg_right hnum (mul_nonneg hA.le hB.le)

private theorem integral_scale_mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} {c : ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hab : ∀ᵐ ω ∂μ, a ω ≤ c * b ω) :
    (∫ ω, a ω ∂μ) ≤ c * (∫ ω, b ω ∂μ) := by
  rw [← integral_const_mul]
  exact integral_mono_ae ha (hb.const_mul c) hab

private theorem posterior_bound (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (a b f g : Ω → ℝ) (h ε : ℝ) (hh : 1 ≤ h)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (haf : Integrable (fun ω => a ω * f ω) μ)
    (hbf : Integrable (fun ω => b ω * f ω) μ)
    (hbg : Integrable (fun ω => b ω * g ω) μ)
    (hw : ∀ᵐ ω ∂μ, 0 ≤ a ω ∧ 0 ≤ b ω ∧ a ω ≤ h * b ω ∧ b ω ≤ h * a ω)
    (hf : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ 1 ∧ 0 ≤ g ω ∧ g ω ≤ 1 ∧ |f ω - g ω| ≤ ε)
    (hA : 0 < (∫ ω, a ω ∂μ)) :
    0 < (∫ ω, b ω ∂μ) ∧
      |posteriorMean μ a f - posteriorMean μ b g| ≤ ε + (h - 1) / (h + 1) := by
  let A := ∫ ω, a ω ∂μ
  let B := ∫ ω, b ω ∂μ
  let X := ∫ ω, a ω * f ω ∂μ
  let Y := ∫ ω, b ω * f ω ∂μ
  let Z := ∫ ω, b ω * g ω ∂μ
  change 0 < A at hA
  have hAB : A ≤ h * B := integral_scale_mono ha hb (hw.mono fun _ hwω => hwω.2.2.1)
  have hB : 0 < B := pos_of_mul_pos_right (hA.trans_le hAB) (by linarith)
  have weight_bounds {k : Ω → ℝ} (hk : ∀ᵐ ω ∂μ, 0 ≤ k ω)
      (hak : Integrable (fun ω => a ω * k ω) μ) (hbk : Integrable (fun ω => b ω * k ω) μ) :
      0 ≤ (∫ ω, a ω * k ω ∂μ) ∧ 0 ≤ (∫ ω, b ω * k ω ∂μ) ∧
        (∫ ω, a ω * k ω ∂μ) ≤ h * (∫ ω, b ω * k ω ∂μ) ∧
        (∫ ω, b ω * k ω ∂μ) ≤ h * (∫ ω, a ω * k ω ∂μ) := by
    refine ⟨integral_nonneg_of_ae ?_, integral_nonneg_of_ae ?_,
      integral_scale_mono hak hbk ?_, integral_scale_mono hbk hak ?_⟩
    · filter_upwards [hw, hk] with ω hwω hkω
      exact mul_nonneg hwω.1 hkω
    · filter_upwards [hw, hk] with ω hwω hkω
      exact mul_nonneg hwω.2.1 hkω
    · filter_upwards [hw, hk] with ω hwω hkω
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hwω.2.2.1 hkω
    · filter_upwards [hw, hk] with ω hwω hkω
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hwω.2.2.2 hkω
  -- The contributions of `f` and `1 - f` give the two sides of each posterior odds ratio.
  obtain ⟨hX, hY, hXY, hYX⟩ := weight_bounds (hf.mono fun _ hfω => hfω.1) haf hbf
  have hafc : Integrable (fun ω => a ω * (1 - f ω)) μ := by
    simpa only [mul_sub, mul_one] using ha.sub' haf
  have hbfc : Integrable (fun ω => b ω * (1 - f ω)) μ := by
    simpa only [mul_sub, mul_one] using hb.sub' hbf
  obtain ⟨hAc, hBc, hABc, hBAc⟩ :=
    weight_bounds (hf.mono fun _ hfω => sub_nonneg.mpr hfω.2.1) hafc hbfc
  have hAc_eq : (∫ ω, a ω * (1 - f ω) ∂μ) = A - X := by
    simpa only [mul_sub, mul_one] using integral_sub ha haf
  have hBc_eq : (∫ ω, b ω * (1 - f ω) ∂μ) = B - Y := by
    simpa only [mul_sub, mul_one] using integral_sub hb hbf
  simp only [hAc_eq, hBc_eq] at hAc hBc hABc hBAc
  have hs₁ : X / A - Y / B ≤ (h - 1) / (h + 1) :=
    normalized_gap_le hh hA hB (sub_nonneg.mp hAc) hY (sub_nonneg.mp hBc) hXY hBAc
  have hs₂ : Y / B - X / A ≤ (h - 1) / (h + 1) :=
    normalized_gap_le hh hB hA (sub_nonneg.mp hBc) hX (sub_nonneg.mp hAc) hYX hABc
  have hs : |X / A - Y / B| ≤ (h - 1) / (h + 1) :=
    abs_le.mpr ⟨by linarith only [hs₂], hs₁⟩
  have htest_int : |Y - Z| ≤ ε * B := by
    dsimp only [Y, Z]
    rw [← integral_sub hbf hbg]
    refine abs_integral_le_integral_abs.trans (integral_scale_mono (hbf.sub' hbg).abs hb ?_)
    filter_upwards [hw, hf] with ω hwω hfω
    rw [← mul_sub, abs_mul, abs_of_nonneg hwω.2.1, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hfω.2.2.2.2 hwω.2.1
  have htest : |Y / B - Z / B| ≤ ε := by
    rw [← sub_div, abs_div, abs_of_pos hB]
    exact (div_le_iff₀ hB).2 htest_int
  refine ⟨hB, ?_⟩
  change |X / A - Z / B| ≤ _
  calc
    _ ≤ |X / A - Y / B| + |Y / B - Z / B| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [hs, htest]

theorem OMA.solution : type_of% @OMA.S_mo_322505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact likelihood_bounds
  · intro u z z' obs δ hδ hzero hz hz'
    have herr (n : ℕ) : |z n - z' n| ≤ δ * ((n : ℝ) + 1) := by
      induction n with
      | zero => simpa using hzero
      | succ n ih =>
        have hstep : z (n + 1) - z' (n + 1) =
            (z n - z' n) + -(z' (n + 1) - (z' n + u n)) := by
          rw [hz n]
          ring
        change |z (n + 1) - z' (n + 1)| ≤ _
        rw [hstep, Nat.cast_succ]
        calc
          _ ≤ |z n - z' n| + |-(z' (n + 1) - (z' n + u n))| := abs_add_le _ _
          _ ≤ δ * ((n : ℝ) + 1) + δ := by rw [abs_neg]; exact add_le_add ih (hz' n)
          _ = _ := by ring
    have path_bound (s t : ℕ → ℝ) (hst : ∀ i, |s i - t i| ≤ δ * ((i : ℝ) + 1)) (n : ℕ) :
        pathWeight obs s n ≤ Real.exp (accumulatedError δ n) * pathWeight obs t n := by
      have hterms (i : ℕ) := likelihood_bounds (obs i) (s i) (t i) (δ * ((i : ℝ) + 1))
        (by positivity) (hst i)
      unfold pathWeight
      calc
        (∏ i ∈ range (n + 1), likelihood (obs i) (s i)) ≤
            ∏ i ∈ range (n + 1), Real.exp (δ * ((i : ℝ) + 1)) * likelihood (obs i) (t i) :=
          prod_le_prod (fun i _ => (hterms i).1.le) (fun i _ => (hterms i).2.2.1)
        _ = _ := by rw [prod_mul_distrib, ← Real.exp_sum, accumulated_sum]
    exact ⟨herr, fun n => ⟨path_bound z z' herr n,
      path_bound z' z (fun i => (abs_sub_comm (z' i) (z i)) ▸ herr i) n⟩⟩
  · exact posterior_bound
  · exact overflow_bound
