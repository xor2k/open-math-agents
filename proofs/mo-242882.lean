import OMAStatements.S_mo_242882

namespace OMA.S_mo_242882.Helper

private lemma part1 (T : ℝ) (hT : 0 ≤ T)
    (a₁₁ a₁₂ a₂₁ a₂₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ g : ℝ → ℝ)
    (hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt φ₁₁ (a₁₁ t * φ₁₁ t + a₁₂ t * φ₂₁ t) t ∧
      HasDerivAt φ₁₂ (a₁₁ t * φ₁₂ t + a₁₂ t * φ₂₂ t) t ∧
      HasDerivAt φ₂₁ (a₂₁ t * φ₁₁ t + a₂₂ t * φ₂₁ t) t ∧
      HasDerivAt φ₂₂ (a₂₁ t * φ₁₂ t + a₂₂ t * φ₂₂ t) t ∧
      HasDerivAt g (a₁₁ t + a₂₂ t) t)
    (hdet0 : mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ 0 = 1)
    (hg0 : g 0 = 0) :
    (∀ t ∈ Set.Icc 0 T,
      HasDerivAt (mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂)
        ((a₁₁ t + a₂₂ t) * mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ t) t) ∧
    (∀ t ∈ Set.Icc 0 T, mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ t = Real.exp (g t)) ∧
    0 < mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ T ∧
    (mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ T < 1 ↔ g T < 0) ∧
    (1 < mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂ T ↔ 0 < g T) := by
  let D := mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂
  have hD : ∀ t ∈ Set.Icc 0 T, HasDerivAt D ((a₁₁ t + a₂₂ t) * D t) t := by
    intro t ht
    obtain ⟨h11, h12, h21, h22, _⟩ := hderiv t ht
    apply ((h11.mul h22).sub (h12.mul h21)).congr_deriv
    dsimp [D, mat2Det]
    ring
  let F := fun t => D t * Real.exp (-g t)
  have hF : ∀ t ∈ Set.Icc 0 T, HasDerivAt F 0 t := by
    intro t ht
    obtain ⟨_, _, _, _, hg⟩ := hderiv t ht
    apply ((hD t ht).mul hg.neg.exp).congr_deriv
    ring
  have hF0 : F 0 = 1 := by simp [F, D, hdet0, hg0]
  have hexp : ∀ t ∈ Set.Icc 0 T, D t = Real.exp (g t) := by
    intro t ht
    have hle := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
      (C := 0)
      (fun x hx => (hF x hx).differentiableAt)
      (fun x hx => by simp [(hF x hx).deriv])
      (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl, hT⟩) ht
    have heq : F t = F 0 := sub_eq_zero.mp (by simpa using hle)
    calc
      D t = F t * Real.exp (g t) := by
        dsimp [F]
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.exp (g t) := by rw [heq, hF0, one_mul]
  have hDT := hexp T ⟨hT, le_rfl⟩
  change _ ∧ _ ∧ 0 < D T ∧ (D T < 1 ↔ g T < 0) ∧ (1 < D T ↔ 0 < g T)
  refine ⟨hD, hexp, ?_⟩
  rw [hDT, Real.exp_lt_one_iff, Real.one_lt_exp_iff]
  exact ⟨Real.exp_pos _, Iff.rfl, Iff.rfl⟩

private lemma part3a (M' Rh h : ℝ → ℝ) (t₀ m₀ C : ℝ)
    (hm₀ : m₀ ≠ 0) (hC : 0 ≤ C)
    (hh : Filter.Tendsto h (nhds 0) (nhds t₀))
    (hM' : Filter.Tendsto M' (nhds t₀) (nhds m₀))
    (hRh : ∃ δ > 0, ∀ ε, |ε| < δ → |Rh ε| ≤ C) :
    ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let μ := 1 + ε * M' (h ε) + ε ^ 2 * Rh ε
      |μ - (1 + ε * m₀)| ≤ (1 / 2 : ℝ) * |ε * m₀| ∧
      (ε * m₀ < 0 → 0 < μ ∧ μ < 1) ∧
      (0 < ε * m₀ → 1 < μ) := by
  have hm : 0 < |m₀| := abs_pos.mpr hm₀
  have hcomp : Filter.Tendsto (fun ε => M' (h ε)) (nhds 0) (nhds m₀) := hM'.comp hh
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ :=
    Metric.tendsto_nhds_nhds.mp hcomp (|m₀| / 4) (by positivity)
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := hRh
  refine ⟨min δ₁ (min δ₂ (min (|m₀| / (4 * (C + 1))) (1 / (2 * |m₀|)))),
    by positivity, ?_⟩
  intro ε _ hε
  simp only [lt_min_iff] at hε
  obtain ⟨hε1, hε2, hε3, hε4⟩ := hε
  have hM : |M' (h ε) - m₀| < |m₀| / 4 := by
    simpa [Real.dist_eq] using hδ₁ (by simpa [Real.dist_eq] using hε1)
  have hR : |ε * Rh ε| ≤ |m₀| / 4 := by
    rw [abs_mul]
    calc
      |ε| * |Rh ε| ≤ |ε| * (C + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hδ₂ ε hε2]) (abs_nonneg _)
      _ ≤ |m₀| / 4 := by
        have hmul := (lt_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp hε3
        linarith only [hmul]
  have hdiff : |M' (h ε) - m₀ + ε * Rh ε| ≤ |m₀| / 2 :=
    (abs_add_le _ _).trans (by linarith)
  have hsmall : |ε * m₀| < 1 / 2 := by
    rw [abs_mul]
    have hmul := (lt_div_iff₀ (show 0 < 2 * |m₀| by positivity)).mp hε4
    linarith only [hmul]
  let μ := 1 + ε * M' (h ε) + ε ^ 2 * Rh ε
  change |μ - (1 + ε * m₀)| ≤ _ ∧ (_ → 0 < μ ∧ μ < 1) ∧ (_ → 1 < μ)
  have hbound : |μ - (1 + ε * m₀)| ≤ (1 / 2 : ℝ) * |ε * m₀| := by
    have heq : μ - (1 + ε * m₀) = ε * (M' (h ε) - m₀ + ε * Rh ε) := by
      dsimp [μ]
      ring
    rw [heq, abs_mul, abs_mul]
    calc
      |ε| * |M' (h ε) - m₀ + ε * Rh ε| ≤ |ε| * (|m₀| / 2) :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = (1 / 2 : ℝ) * (|ε| * |m₀|) := by ring
  refine ⟨hbound, ?_, ?_⟩
  · intro hneg
    rw [abs_of_neg hneg] at hbound hsmall
    obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp hbound
    constructor <;> linarith only [hneg, hsmall, hlo, hhi]
  · intro hpos
    rw [abs_of_pos hpos] at hbound
    obtain ⟨_, hlo⟩ := abs_sub_le_iff.mp hbound
    linarith only [hpos, hlo]

private lemma part3b (f f' : ℝ → ℝ) (hstar r ρ : ℝ)
    (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hfix : f hstar = hstar)
    (hderiv : ∀ x ∈ Set.Icc (hstar - r) (hstar + r), HasDerivAt f (f' x) x ∧ |f' x| ≤ ρ)
    (x : ℝ) (hx : x ∈ Set.Icc (hstar - r) (hstar + r)) (n : ℕ) :
    |f^[n] x - hstar| ≤ ρ ^ n * |x - hstar| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxr : |x - hstar| ≤ r :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hρn : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1.le
    have hfnr : |f^[n] x - hstar| ≤ r := by
      calc
        |f^[n] x - hstar| ≤ ρ ^ n * |x - hstar| := ih
        _ ≤ 1 * r := mul_le_mul hρn hxr (abs_nonneg _) zero_le_one
        _ = r := one_mul r
    have hfn_mem : f^[n] x ∈ Set.Icc (hstar - r) (hstar + r) := by
      obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hfnr
      exact ⟨by linarith, by linarith⟩
    have hstar_mem : hstar ∈ Set.Icc (hstar - r) (hstar + r) := ⟨by linarith, by linarith⟩
    have hmv := (convex_Icc (hstar - r) (hstar + r)).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (hderiv y hy).1.differentiableAt)
      (fun y hy => by
        rw [(hderiv y hy).1.deriv]
        exact (hderiv y hy).2)
      hstar_mem hfn_mem
    simp only [Real.norm_eq_abs, hfix] at hmv
    rw [Function.iterate_succ_apply']
    calc
      |f (f^[n] x) - hstar| ≤ ρ * |f^[n] x - hstar| := hmv
      _ ≤ ρ * (ρ ^ n * |x - hstar|) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (n + 1) * |x - hstar| := by rw [pow_succ']; ring

private noncomputable def moment (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ n

private lemma cos_integrable (a : ℝ) (n : ℕ) :
    IntervalIntegrable (fun θ : ℝ => a * Real.cos θ ^ n) MeasureTheory.volume 0 (2 * Real.pi) :=
  (continuous_const.mul (Real.continuous_cos.pow n)).intervalIntegrable _ _

private lemma moment_step (n : ℕ) :
    ((n : ℝ) + 2) * moment (n + 2) = ((n : ℝ) + 1) * moment n := by
  let f := fun θ => Real.sin θ * Real.cos θ ^ (n + 1)
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt f (((n : ℝ) + 2) * Real.cos θ ^ (n + 2) -
        ((n : ℝ) + 1) * Real.cos θ ^ n) θ := by
    intro θ _
    apply ((Real.hasDerivAt_sin θ).mul ((Real.hasDerivAt_cos θ).pow (n + 1))).congr_deriv
    change Real.cos θ * Real.cos θ ^ (n + 1) +
      Real.sin θ * (((n + 1 : ℕ) : ℝ) * Real.cos θ ^ n * (-Real.sin θ)) = _
    simp only [pow_succ', Nat.cast_add, Nat.cast_one]
    linear_combination -((n : ℝ) + 1) * Real.cos θ ^ n * Real.sin_sq_add_cos_sq θ
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((cos_integrable ((n : ℝ) + 2) (n + 2)).sub (cos_integrable ((n : ℝ) + 1) n))
  rw [intervalIntegral.integral_sub (cos_integrable ((n : ℝ) + 2) (n + 2))
    (cos_integrable ((n : ℝ) + 1) n)] at hi
  simp only [intervalIntegral.integral_const_mul, f, Real.sin_two_pi,
    Real.sin_zero, zero_mul, sub_zero] at hi
  exact sub_eq_zero.mp hi

private lemma integral_cos_poly (a b c d : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), a * Real.cos θ ^ 0 + b * Real.cos θ ^ 2 +
      c * Real.cos θ ^ 4 + d * Real.cos θ ^ 6) =
      a * (2 * Real.pi) + b * Real.pi + c * (3 / 4 * Real.pi) + d * (5 / 8 * Real.pi) := by
  have h0 : moment 0 = 2 * Real.pi := by simp [moment]
  have h2 : moment 2 = Real.pi := by
    have hs := moment_step 0
    norm_num at hs
    linarith only [hs, h0]
  have h4 : moment 4 = 3 / 4 * Real.pi := by
    have hs := moment_step 2
    norm_num at hs
    linarith only [hs, h2]
  have h6 : moment 6 = 5 / 8 * Real.pi := by
    have hs := moment_step 4
    norm_num at hs
    linarith only [hs, h4]
  have ha := cos_integrable a 0
  have hb := cos_integrable b 2
  have hc := cos_integrable c 4
  have hd := cos_integrable d 6
  rw [intervalIntegral.integral_add ((ha.add hb).add hc) hd,
    intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb]
  simp only [intervalIntegral.integral_const_mul]
  change a * moment 0 + b * moment 2 + c * moment 4 + d * moment 6 = _
  rw [h0, h2, h4, h6]

private lemma lienardAbelian_eq (c₀ c₁ c₂ t : ℝ) (ht : 0 < t) :
    lienardAbelian c₀ c₁ c₂ t = -Real.pi * t * (2 * c₀ + c₁ * t + c₂ * t ^ 2) := by
  have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have hfour : Real.sqrt (2 * t) ^ 4 = (2 * t) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  have hfun : (fun θ => lienardP c₀ c₁ c₂ (Real.sqrt (2 * t) * Real.cos θ)
      (Real.sqrt (2 * t) * Real.sin θ) * (-(Real.sqrt (2 * t) * Real.sin θ))) =
      fun θ => (-2 * c₀ * t) * Real.cos θ ^ 0 +
        (2 * c₀ * t - 4 * c₁ * t ^ 2) * Real.cos θ ^ 2 +
        (4 * c₁ * t ^ 2 - 8 * c₂ * t ^ 3) * Real.cos θ ^ 4 +
        (8 * c₂ * t ^ 3) * Real.cos θ ^ 6 := by
    funext θ
    have hsin : (Real.sqrt (2 * t) * Real.sin θ) * -(Real.sqrt (2 * t) * Real.sin θ) =
        -(2 * t * (1 - Real.cos θ ^ 2)) := by
      calc
        _ = -(Real.sqrt (2 * t) ^ 2 * Real.sin θ ^ 2) := by ring
        _ = _ := by rw [hsq, Real.sin_sq]
    simp only [lienardP]
    rw [mul_assoc, hsin]
    simp only [mul_pow, hsq, hfour, pow_zero]
    ring
  unfold lienardAbelian
  rw [hfun, integral_cos_poly]
  ring

private lemma lienardDivIntegral_eq (c₀ c₁ c₂ t : ℝ) (ht : 0 < t) :
    lienardDivIntegral c₀ c₁ c₂ t = Real.pi * (-2 * c₀ - 2 * c₁ * t - 3 * c₂ * t ^ 2) := by
  have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have hfour : Real.sqrt (2 * t) ^ 4 = (2 * t) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  have hfun : (fun θ => -(c₀ + c₁ * (Real.sqrt (2 * t) * Real.cos θ) ^ 2 +
      c₂ * (Real.sqrt (2 * t) * Real.cos θ) ^ 4)) =
      fun θ => (-c₀) * Real.cos θ ^ 0 + (-2 * c₁ * t) * Real.cos θ ^ 2 +
        (-4 * c₂ * t ^ 2) * Real.cos θ ^ 4 + 0 * Real.cos θ ^ 6 := by
    funext θ
    simp only [mul_pow, hsq, hfour, pow_zero]
    ring
  unfold lienardDivIntegral
  rw [hfun, integral_cos_poly]
  ring

private lemma part4 (c₀ c₁ c₂ t : ℝ) (ht : 0 < t) :
    lienardAbelian c₀ c₁ c₂ t = -Real.pi * t * (2 * c₀ + c₁ * t + c₂ * t ^ 2) ∧
    lienardDivIntegral c₀ c₁ c₂ t = Real.pi * (-2 * c₀ - 2 * c₁ * t - 3 * c₂ * t ^ 2) ∧
    HasDerivAt (lienardAbelian c₀ c₁ c₂) (lienardDivIntegral c₀ c₁ c₂ t) t ∧
    lienardAbelian (-1) 1 0 2 = 0 ∧
    lienardDivIntegral (-1) 1 0 2 = -(2 * Real.pi) ∧
    lienardAbelian 1 (-3) 1 1 = 0 ∧
    lienardAbelian 1 (-3) 1 2 = 0 ∧
    0 < lienardDivIntegral 1 (-3) 1 1 ∧
    lienardDivIntegral 1 (-3) 1 2 < 0 := by
  have hA := lienardAbelian_eq c₀ c₁ c₂ t ht
  have hD := lienardDivIntegral_eq c₀ c₁ c₂ t ht
  have hderiv : HasDerivAt (lienardAbelian c₀ c₁ c₂) (lienardDivIntegral c₀ c₁ c₂ t) t := by
    let p : ℝ → ℝ := fun s => -Real.pi * s * (2 * c₀ + c₁ * s + c₂ * s ^ 2)
    have hp : HasDerivAt p (lienardDivIntegral c₀ c₁ c₂ t) t := by
      have h1 := (hasDerivAt_id t).const_mul (-Real.pi)
      have h2 := ((hasDerivAt_const t (2 * c₀)).add ((hasDerivAt_id t).const_mul c₁)).add
        (((hasDerivAt_id t).pow 2).const_mul c₂)
      apply (h1.mul h2).congr_deriv
      rw [hD]
      dsimp
      ring
    have hev : lienardAbelian c₀ c₁ c₂ =ᶠ[nhds t] p := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact lienardAbelian_eq c₀ c₁ c₂ s hs
    exact hp.congr_of_eventuallyEq hev
  refine ⟨hA, hD, hderiv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lienardAbelian_eq (-1) 1 0 2 (by norm_num)]
    ring
  · rw [lienardDivIntegral_eq (-1) 1 0 2 (by norm_num)]
    ring
  · rw [lienardAbelian_eq 1 (-3) 1 1 (by norm_num)]
    ring
  · rw [lienardAbelian_eq 1 (-3) 1 2 (by norm_num)]
    ring
  · rw [lienardDivIntegral_eq 1 (-3) 1 1 (by norm_num)]
    linarith [Real.pi_pos]
  · rw [lienardDivIntegral_eq 1 (-3) 1 2 (by norm_num)]
    linarith [Real.pi_pos]

end OMA.S_mo_242882.Helper

theorem OMA.solution : type_of% @OMA.S_mo_242882.main := by
  refine ⟨OMA.S_mo_242882.Helper.part1, ?_,
    ⟨OMA.S_mo_242882.Helper.part3a, OMA.S_mo_242882.Helper.part3b⟩,
    OMA.S_mo_242882.Helper.part4⟩
  intro ε Hx Hy Hxy P Q Py Qx
  constructor <;> ring
