import OMAStatements.S_mo_428017

/-!
# The large field problem in a single mode phi^4 model

Source: https://mathoverflow.net/questions/428017
Credit: @Kay0k1
-/

open MeasureTheory ProbabilityTheory Filter Topology

private lemma int_pow (v : NNReal) (k : ℕ) :
    Integrable (fun z : ℝ => z ^ k) (gaussianReal 0 v) := by
  have h : MemLp (id : ℝ → ℝ) (k : ENNReal) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' _ (by simp)
  have h2 := h.integrable_norm_pow'
  refine h2.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  simp

private lemma moment_one (v : NNReal) : ∫ z : ℝ, z ^ 1 ∂(gaussianReal 0 v) = 0 := by
  simp [integral_id_gaussianReal]

private lemma moment_two (v : NNReal) : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa [integral_id_gaussianReal] using h

private lemma shifted (v : NNReal) (n : ℕ) (phi : ℝ) :
    ∫ z, (phi + z) ^ n ∂(gaussianReal 0 v)
      = ∑ k ∈ Finset.range (n + 1),
          (∫ z : ℝ, z ^ k ∂(gaussianReal 0 v)) * phi ^ (n - k) * (n.choose k : ℝ) := by
  have h : ∀ z : ℝ, (phi + z) ^ n
      = ∑ k ∈ Finset.range (n + 1), z ^ k * phi ^ (n - k) * (n.choose k : ℝ) := by
    intro z
    rw [add_comm, add_pow]
  simp_rw [h]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, integral_mul_const]
  · intro k _
    exact ((int_pow v k).mul_const _).mul_const _

theorem OMA.solution : type_of% @OMA.S_mo_428017.main := by
  intro lam v w hlam hv hw
  dsimp only
  have hbare : Integrable (fun phi : ℝ => Real.exp (-lam * phi ^ 4)) volume := by
    have hg : Integrable (fun x : ℝ => Real.exp lam * Real.exp (-(2 * lam) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by linarith)).const_mul _
    refine hg.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hlam.le (sq_nonneg (x ^ 2 - 1))]
  have hexact : ∀ phi : ℝ,
      0 < ∫ z, Real.exp (-lam * (phi + z) ^ 4) ∂(gaussianReal 0 v) ∧
      ∫ z, Real.exp (-lam * (phi + z) ^ 4) ∂(gaussianReal 0 v) ≤ 1 ∧
      0 ≤ -Real.log (∫ z, Real.exp (-lam * (phi + z) ^ 4) ∂(gaussianReal 0 v)) := by
    intro phi
    have hle : ∀ z : ℝ, Real.exp (-lam * (phi + z) ^ 4) ≤ 1 := by
      intro z
      rw [Real.exp_le_one_iff]
      have : 0 ≤ lam * (phi + z) ^ 4 := mul_nonneg hlam.le (by positivity)
      linarith
    have hint : Integrable (fun z : ℝ => Real.exp (-lam * (phi + z) ^ 4)) (gaussianReal 0 v) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle z
    have hpos := integral_exp_pos hint
    have h1 : ∫ z, Real.exp (-lam * (phi + z) ^ 4) ∂(gaussianReal 0 v) ≤ 1 := by
      have := integral_mono hint (integrable_const (1 : ℝ)) hle
      simpa using this
    exact ⟨hpos, h1, neg_nonneg.mpr (Real.log_nonpos hpos.le h1)⟩
  set S2 : ℝ → ℝ := fun phi => lam * (∫ z, (phi + z) ^ 4 ∂(gaussianReal 0 v))
    - lam ^ 2 / 2 * ((∫ z, (phi + z) ^ 8 ∂(gaussianReal 0 v))
      - (∫ z, (phi + z) ^ 4 ∂(gaussianReal 0 v)) ^ 2) with hS2
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, ∀ k, m k = ∫ z : ℝ, z ^ k ∂(gaussianReal 0 v) :=
    ⟨_, fun _ => rfl⟩
  have m0 : m 0 = 1 := by rw [hm]; simp
  have m1 : m 1 = 0 := by rw [hm]; exact moment_one v
  have m2 : m 2 = (v : ℝ) := by rw [hm]; exact moment_two v
  let B : ℝ → ℝ := fun t =>
    -8 * lam ^ 2 * v
    + t * (-(lam ^ 2 / 2) * (56 * m 3 - 8 * m 3))
    + t ^ 2 * (lam - lam ^ 2 / 2 * (70 * m 4 - (36 * (v : ℝ) ^ 2 + 2 * m 4)))
    + t ^ 3 * (-(lam ^ 2 / 2) * (56 * m 5 - 48 * (v : ℝ) * m 3))
    + t ^ 4 * (lam * (6 * v) - lam ^ 2 / 2 * (28 * m 6 - (16 * m 3 ^ 2 + 12 * v * m 4)))
    + t ^ 5 * (lam * (4 * m 3) - lam ^ 2 / 2 * (8 * m 7 - 8 * m 3 * m 4))
    + t ^ 6 * (lam * m 4 - lam ^ 2 / 2 * (m 8 - m 4 ^ 2))
  have hpoly : ∀ phi : ℝ, phi ≠ 0 → S2 phi = phi ^ 6 * B phi⁻¹ := by
    intro phi hphi
    simp only [hS2, shifted, ← hm, B]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2]
    norm_num [Nat.choose_succ_succ, Nat.choose_zero_succ]
    field_simp
    ring
  have hB : Continuous B := by fun_prop
  have hB0 : B 0 = -8 * lam ^ 2 * v := by simp [B]
  have hvpos : (0 : ℝ) < v := by
    have : 0 < v := pos_iff_ne_zero.mpr hv
    exact_mod_cast this
  have hneg : -8 * lam ^ 2 * (v : ℝ) < 0 := by
    have : 0 < lam ^ 2 * (v : ℝ) := mul_pos (pow_pos hlam 2) hvpos
    linarith
  have hlim : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0) →
      Tendsto (fun x : ℝ => x ^ 6) l atTop → (∀ᶠ x in l, x ≠ 0) → Tendsto S2 l atBot := by
    intro l h1 h2 h3
    have hb : Tendsto (fun x => B x⁻¹) l (𝓝 (-8 * lam ^ 2 * v)) := by
      rw [← hB0]
      exact (hB.tendsto 0).comp h1
    refine (h2.atTop_mul_neg hneg hb).congr' ?_
    filter_upwards [h3] with x hx
    exact (hpoly x hx).symm
  have htop : Tendsto S2 atTop atBot :=
    hlim atTop tendsto_inv_atTop_zero (tendsto_pow_atTop (by norm_num)) (eventually_ne_atTop 0)
  have hbot : Tendsto S2 atBot atBot := by
    refine hlim atBot tendsto_inv_atBot_zero ?_ (eventually_ne_atBot 0)
    have : Tendsto (fun x : ℝ => (-x) ^ 6) atBot atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop
    refine this.congr fun x => ?_
    ring
  refine ⟨hbare, hexact, htop, hbot, ?_⟩
  intro hI
  rw [gaussianReal_of_var_ne_zero 0 hw,
    integrable_withDensity_iff (measurable_gaussianPDF 0 w)
      (Eventually.of_forall fun x => by simp [gaussianPDF])] at hI
  have hwpos : (0 : ℝ) < w := by
    have : 0 < w := pos_iff_ne_zero.mpr hw
    exact_mod_cast this
  set c : ℝ := (Real.sqrt (2 * Real.pi * w))⁻¹ with hc
  have hcpos : 0 < c := by
    rw [hc]
    have : 0 < 2 * Real.pi * (w : ℝ) := by
      have := Real.pi_pos
      positivity
    exact inv_pos.mpr (Real.sqrt_pos.mpr this)
  have hS6 : ∀ᶠ x in atTop, S2 x ≤ -(4 * lam ^ 2 * v) * x ^ 6 := by
    have hb : Tendsto (fun x : ℝ => B x⁻¹) atTop (𝓝 (-8 * lam ^ 2 * v)) := by
      rw [← hB0]
      exact (hB.tendsto 0).comp tendsto_inv_atTop_zero
    have hlt : ∀ᶠ x in atTop, B x⁻¹ < -(4 * lam ^ 2 * v) :=
      hb.eventually_lt_const (by linarith)
    filter_upwards [hlt, eventually_ne_atTop 0] with x hx hx0
    rw [hpoly x hx0, mul_comm (-(4 * lam ^ 2 * (v : ℝ)))]
    exact mul_le_mul_of_nonneg_left hx.le (by positivity)
  have hbig : ∀ᶠ x in atTop,
      1 ≤ Real.exp (-(S2 x)) * (gaussianPDF 0 w x).toReal := by
    have h4 : Tendsto (fun x : ℝ => x ^ 4) atTop atTop := tendsto_pow_atTop (by norm_num)
    have h2 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hk : 0 < 4 * lam ^ 2 * (v : ℝ) := by
      have : 0 < lam ^ 2 * (v : ℝ) := mul_pos (pow_pos hlam 2) hvpos
      linarith
    filter_upwards [hS6,
      h4.eventually_ge_atTop ((1 / (2 * w) + 1) / (4 * lam ^ 2 * v)),
      h2.eventually_ge_atTop (-Real.log c), eventually_ge_atTop 1] with x hx hx4 hx2 hx1
    have hden : (gaussianPDF 0 w x).toReal = c * Real.exp (-x ^ 2 / (2 * w)) := by
      rw [toReal_gaussianPDF, gaussianPDFReal, sub_zero]
    have hce : c = Real.exp (Real.log c) := (Real.exp_log hcpos).symm
    rw [hden, hce, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    have h5 : 1 / (2 * (w : ℝ)) + 1 ≤ x ^ 4 * (4 * lam ^ 2 * v) := (div_le_iff₀ hk).mp hx4
    have h6 : (1 / (2 * (w : ℝ)) + 1) * x ^ 2 ≤ (4 * lam ^ 2 * v) * x ^ 6 := by
      have := mul_le_mul_of_nonneg_right h5 (sq_nonneg x)
      calc (1 / (2 * (w : ℝ)) + 1) * x ^ 2 ≤ x ^ 4 * (4 * lam ^ 2 * v) * x ^ 2 := this
        _ = (4 * lam ^ 2 * v) * x ^ 6 := by ring
    have h7 : -x ^ 2 / (2 * (w : ℝ)) = -(1 / (2 * (w : ℝ)) * x ^ 2) := by ring
    rw [h7]
    nlinarith
  obtain ⟨a, ha⟩ := eventually_atTop.mp hbig
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ici a) volume := by
    refine (hI.integrableOn (s := Set.Ici a)).mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun x hx => ?_)
    rw [norm_one]
    exact ha x hx
  rw [integrableOn_const_iff] at hone
  simp at hone
