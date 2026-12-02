import OMAStatements.S_mo_448357

open MeasureTheory Set
open scoped ENNReal

namespace OMA.Mo448357

open OMA.S_mo_448357

noncomputable section

private def radiusSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

private def radialDot (p : ℝ × ℝ) (θ : ℝ) : ℝ :=
  p.1 * Real.cos θ + p.2 * Real.sin θ

private def inward (p : ℝ × ℝ) (θ : ℝ) : Bool :=
  if radialDot p θ ≤ 0 then true else false

private def step (p : ℝ × ℝ) (θ : ℝ) : ℝ × ℝ :=
  let s : ℝ := if inward p θ then 1 else -1
  (p.1 + s * Real.cos θ, p.2 + s * Real.sin θ)

private theorem measurable_radiusSq : Measurable radiusSq := by
  unfold radiusSq
  fun_prop

private theorem measurable_radialDot :
    Measurable (fun z : (ℝ × ℝ) × ℝ => radialDot z.1 z.2) := by
  unfold radialDot
  fun_prop

private theorem measurable_inward :
    Measurable (fun z : (ℝ × ℝ) × ℝ => inward z.1 z.2) :=
  measurable_const.ite (measurableSet_le measurable_radialDot measurable_const) measurable_const

private theorem measurable_step : Measurable (fun z : (ℝ × ℝ) × ℝ => step z.1 z.2) := by
  have hs : Measurable (fun z : (ℝ × ℝ) × ℝ => if inward z.1 z.2 then (1 : ℝ) else -1) :=
    measurable_const.ite (measurable_inward (MeasurableSet.singleton true)) measurable_const
  unfold step
  dsimp only
  fun_prop

private theorem radiusSq_step (p : ℝ × ℝ) (θ : ℝ) :
    radiusSq (step p θ) = radiusSq p + 1 - 2 * |radialDot p θ| := by
  by_cases h : radialDot p θ ≤ 0
  · rw [abs_of_nonpos h]
    simp [step, inward, h, radiusSq]
    unfold radialDot
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · rw [abs_of_nonneg (le_of_not_ge h)]
    simp [step, inward, h, radiusSq]
    unfold radialDot
    nlinarith [Real.sin_sq_add_cos_sq θ]

private def dropLast {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  x ∘ Fin.castSucc

private theorem measurable_dropLast (n : ℕ) : Measurable (@dropLast n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc

private def greedyPos : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | n + 1, x => step (greedyPos n (dropLast x)) (x (Fin.last n))

private theorem measurable_greedyPos (n : ℕ) : Measurable (greedyPos n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_step.comp ((ih.comp (measurable_dropLast n)).prodMk
      (measurable_pi_apply (Fin.last n)))

-- The greedy rule suggested by mike in MathOverflow question 448357 minimizes the next radius.
private def greedy : Strategy where
  choice n x := inward (greedyPos n (dropLast x)) (x (Fin.last n))
  meas n := measurable_inward.comp
    (((measurable_greedyPos n).comp (measurable_dropLast n)).prodMk
      (measurable_pi_apply (Fin.last n)))

private theorem pos_greedy (θ : ℕ → ℝ) (n : ℕ) :
    pos greedy θ n = greedyPos n (fun i => θ i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pos, greedyPos, ih]
    rfl

private theorem survives_iff (r : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    Survives greedy r n x ↔
      ∀ k (hk : k ≤ n), radiusSq (greedyPos k (fun i => x (Fin.castLE hk i))) < r ^ 2 := by
  show (∀ k ≤ n, radiusSq (pos greedy (fun j => if h : j < n then x ⟨j, h⟩ else 0) k)
    < r ^ 2) ↔ _
  simp only [pos_greedy]
  apply forall_congr' (fun k => forall_congr' (fun hk => ?_))
  have heq : (fun i : Fin k => if h : (i : ℕ) < n then x ⟨i, h⟩ else 0) =
      (fun i : Fin k => x (Fin.castLE hk i)) := by
    funext i
    exact dif_pos (i.isLt.trans_le hk)
  rw [heq]

private theorem survives_succ (r : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Survives greedy r (n + 1) x ↔
      Survives greedy r n (dropLast x) ∧ radiusSq (greedyPos (n + 1) x) < r ^ 2 := by
  simp only [survives_iff]
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega), h (n + 1) le_rfl⟩
  · rintro ⟨h, hlast⟩ k hk
    by_cases hkn : k ≤ n
    · exact h k hkn
    · obtain rfl : k = n + 1 := by omega
      exact hlast

private theorem survives_zero (r : ℝ) (hr : 0 < r) (x : Fin 0 → ℝ) :
    Survives greedy r 0 x := by
  rw [survives_iff]
  intro k hk
  obtain rfl : k = 0 := by omega
  simpa [greedyPos, radiusSq] using (sq_pos_of_pos hr)

private theorem measurableSet_survives (r : ℝ) (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | Survives greedy r n x} := by
  induction n with
  | zero =>
    have heq : {x : Fin 0 → ℝ | Survives greedy r 0 x} =
        {x : Fin 0 → ℝ | radiusSq (greedyPos 0 x) < r ^ 2} := by
      ext x
      simp only [mem_ofPred_eq, survives_iff]
      constructor
      · exact fun h => h 0 le_rfl
      · intro h k hk
        obtain rfl : k = 0 := by omega
        exact h
    rw [heq]
    exact measurableSet_lt (measurable_radiusSq.comp (measurable_greedyPos 0)) measurable_const
  | succ n ih =>
    simp only [survives_succ]
    exact (ih.preimage (measurable_dropLast n)).inter
      (measurableSet_lt (measurable_radiusSq.comp (measurable_greedyPos (n + 1))) measurable_const)

local instance : IsProbabilityMeasure unifAngle where
  measure_univ := by
    rw [unifAngle, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico,
      sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    rw [one_div_mul_cancel (ne_of_gt Real.two_pi_pos), ENNReal.ofReal_one]

private abbrev angles (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => unifAngle)

private theorem small_cos_band (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      volume ({x : ℝ | |Real.cos x| ≤ δ} ∩ Icc (-Real.pi) (3 * Real.pi)) < ε := by
  let μ : Measure ℝ := volume.restrict (Icc (-Real.pi) (3 * Real.pi))
  let band (n : ℕ) : Set ℝ := {x | |Real.cos x| ≤ 1 / ((n : ℝ) + 1)}
  have hmeas (n : ℕ) : MeasurableSet (band n) :=
    measurableSet_le Real.continuous_cos.measurable.abs measurable_const
  have hanti : Antitone band := by
    intro i j hij x hx
    change |Real.cos x| ≤ 1 / ((i : ℝ) + 1)
    have hx' : |Real.cos x| ≤ 1 / ((j : ℝ) + 1) := hx
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact hx'.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hzero : μ (⋂ n, band n) = 0 := by
    refine measure_mono_null (t := range (fun m : ℤ => (m : ℝ) * Real.pi - Real.pi / 2))
      ?_ ((countable_range _).measure_zero μ)
    intro x hx
    have hc : Real.cos x = 0 := by
      by_contra h
      have hp : 0 < |Real.cos x| := abs_pos.mpr h
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / |Real.cos x|)
      have hn' := (div_lt_iff₀ hp).mp hn
      have hx' : |Real.cos x| ≤ 1 / ((n : ℝ) + 1) := mem_iInter.mp hx n
      have hx'' := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hx'
      nlinarith
    have hs : Real.sin (x + Real.pi / 2) = 0 := by rwa [Real.sin_add_pi_div_two]
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
    exact ⟨m, by dsimp; linarith⟩
  have hfin : μ univ ≠ ∞ := by simp [μ, Real.volume_Icc]
  rw [hanti.measure_iInter (fun n => (hmeas n).nullMeasurableSet)
    ⟨0, ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))⟩] at hzero
  have hlt : (⨅ n, μ (band n)) < ε := hzero.trans_lt hε
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp hlt
  exact ⟨1 / ((n : ℝ) + 1), by positivity, by
    simpa only [μ, Measure.restrict_apply (hmeas n), band] using hn⟩

private theorem measurableSet_nearPerpendicular (p : ℝ × ℝ) :
    MeasurableSet {θ | |radialDot p θ| < 1} :=
  measurableSet_lt (measurable_radialDot.comp (measurable_const.prodMk measurable_id)).abs
    measurable_const

-- Large radii make the set of nearly perpendicular directions uniformly small.
private theorem small_radialDot (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p : ℝ × ℝ, L ≤ radiusSq p →
      unifAngle {θ | |radialDot p θ| < 1} ≤ ε := by
  obtain ⟨δ, hδ, hband⟩ := small_cos_band ε hε
  refine ⟨(1 / δ) ^ 2, sq_nonneg _, ?_⟩
  intro p hp
  let z : ℂ := ⟨p.1, p.2⟩
  have hz : ‖z‖ ^ 2 = radiusSq p := by
    rw [Complex.sq_norm, Complex.normSq_apply, radiusSq]
    change p.1 * p.1 + p.2 * p.2 = p.1 ^ 2 + p.2 ^ 2
    ring
  have hnorm : 1 / δ ≤ ‖z‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (hz ▸ hp)
  have hdot (θ : ℝ) : radialDot p θ = ‖z‖ * Real.cos (θ - z.arg) := by
    calc
      radialDot p θ = Real.cos θ * (‖z‖ * Real.cos z.arg) +
          Real.sin θ * (‖z‖ * Real.sin z.arg) := by
        rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
        unfold radialDot
        dsimp [z]
        ring
      _ = _ := by rw [Real.cos_sub]; ring
  let E : Set ℝ := {θ | |radialDot p θ| < 1}
  let B : Set ℝ := {x | |Real.cos x| ≤ δ} ∩ Icc (-Real.pi) (3 * Real.pi)
  have hE : MeasurableSet E := measurableSet_nearPerpendicular p
  have hB : MeasurableSet B :=
    (measurableSet_le Real.continuous_cos.measurable.abs measurable_const).inter measurableSet_Icc
  have hsub : E ∩ Ico 0 (2 * Real.pi) ⊆ (fun θ : ℝ => θ - z.arg) ⁻¹' B := by
    rintro θ ⟨hθ, hθ'⟩
    change |radialDot p θ| < 1 at hθ
    rw [hdot, abs_mul, abs_of_nonneg (norm_nonneg z)] at hθ
    refine ⟨?_, ?_, ?_⟩
    · change |Real.cos (θ - z.arg)| ≤ δ
      by_contra! hcos
      have hprod : 1 ≤ ‖z‖ * |Real.cos (θ - z.arg)| := by
        calc
          1 = (1 / δ) * δ := (one_div_mul_cancel hδ.ne').symm
          _ ≤ _ := mul_le_mul hnorm hcos.le hδ.le (norm_nonneg _)
      exact (not_le_of_gt hθ) hprod
    · linarith [Complex.arg_le_pi z, hθ'.1]
    · linarith [Complex.neg_pi_lt_arg z, hθ'.2]
  have hscale : ENNReal.ofReal (1 / (2 * Real.pi)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith [Real.pi_gt_three])
      Real.two_pi_pos.le)
  change unifAngle E ≤ ε
  calc
    unifAngle E = ENNReal.ofReal (1 / (2 * Real.pi)) * volume (E ∩ Ico 0 (2 * Real.pi)) := by
      rw [unifAngle, Measure.smul_apply, Measure.restrict_apply hE, smul_eq_mul]
    _ ≤ 1 * volume ((fun θ : ℝ => θ - z.arg) ⁻¹' B) :=
      mul_le_mul' hscale (measure_mono hsub)
    _ = volume B := by
      rw [one_mul, (measurePreserving_sub_right volume z.arg).measure_preimage hB.nullMeasurableSet]
    _ ≤ ε := hband.le

private def weight (a r q : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a * (q - r ^ 2)))

private theorem weight_mono {a r : ℝ} (ha : 0 ≤ a) : Monotone (weight a r) :=
  fun _ _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) ha))

private theorem weight_at_radius (a r : ℝ) : weight a r (r ^ 2) = 1 := by
  simp [weight]

-- Outside the radius cutoff the one-step exponential moment is nonincreasing.
private theorem integral_weight_step (a r L : ℝ) (ha : 1 ≤ a)
    (hL : ∀ p : ℝ × ℝ, L ≤ radiusSq p →
      unifAngle {θ | |radialDot p θ| < 1} ≤ ENNReal.ofReal (Real.exp (-a) / 2))
    (p : ℝ × ℝ) :
    (∫⁻ θ, weight a r (radiusSq (step p θ)) ∂unifAngle) ≤
      weight a r (radiusSq p) + weight a r (L + 1) := by
  have ha₀ : 0 ≤ a := by linarith
  let q := radiusSq p
  have hup (θ : ℝ) : radiusSq (step p θ) ≤ q + 1 := by
    rw [radiusSq_step]
    dsimp [q]
    linarith [abs_nonneg (radialDot p θ)]
  by_cases hq : L ≤ q
  · let E : Set ℝ := {θ | |radialDot p θ| < 1}
    have hE : MeasurableSet E := measurableSet_nearPerpendicular p
    have hdown (θ : ℝ) (hθ : θ ∉ E) : radiusSq (step p θ) ≤ q - 1 := by
      change ¬ |radialDot p θ| < 1 at hθ
      rw [radiusSq_step]
      dsimp [q]
      linarith [le_of_not_gt hθ]
    have hf : (fun θ => weight a r (radiusSq (step p θ))) ≤
        fun θ => E.indicator (fun _ => weight a r (q + 1)) θ + weight a r (q - 1) := by
      intro θ
      change weight a r (radiusSq (step p θ)) ≤
        E.indicator (fun _ => weight a r (q + 1)) θ + weight a r (q - 1)
      by_cases hθ : θ ∈ E
      · rw [indicator_of_mem hθ]
        exact (weight_mono ha₀ (hup θ)).trans le_self_add
      · rw [indicator_of_notMem hθ, zero_add]
        exact weight_mono ha₀ (hdown θ hθ)
    have hneg : Real.exp (-a) ≤ (1 : ℝ) / 2 := by
      have htwo : 2 ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 htwo
    have hplus : Real.exp (a * (q + 1 - r ^ 2)) * (Real.exp (-a) / 2) =
        Real.exp (a * (q - r ^ 2)) / 2 := by
      rw [← mul_div_assoc, ← Real.exp_add]
      rw [show a * (q + 1 - r ^ 2) + -a = a * (q - r ^ 2) by ring]
    have hminus : Real.exp (a * (q - 1 - r ^ 2)) =
        Real.exp (a * (q - r ^ 2)) * Real.exp (-a) := by
      rw [← Real.exp_add]
      rw [show a * (q - 1 - r ^ 2) = a * (q - r ^ 2) + -a by ring]
    calc
      _ ≤ ∫⁻ θ, E.indicator (fun _ => weight a r (q + 1)) θ + weight a r (q - 1) ∂unifAngle :=
        lintegral_mono hf
      _ = weight a r (q + 1) * unifAngle E + weight a r (q - 1) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hE,
          lintegral_const, measure_univ, mul_one]
      _ ≤ weight a r (q + 1) * ENNReal.ofReal (Real.exp (-a) / 2) + weight a r (q - 1) :=
        add_le_add (mul_le_mul' le_rfl (hL p hq)) le_rfl
      _ ≤ weight a r q := by
        simp only [weight]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [hplus, hminus]
        linarith [mul_le_mul_of_nonneg_left hneg (Real.exp_pos (a * (q - r ^ 2))).le]
      _ ≤ _ := le_self_add
  · calc
      _ ≤ ∫⁻ _ : ℝ, weight a r (L + 1) ∂unifAngle :=
        lintegral_mono fun θ => weight_mono ha₀ ((hup θ).trans (by linarith))
      _ = weight a r (L + 1) := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := le_add_self

private theorem lintegral_snoc (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ y, f y ∂angles (n + 1)) =
      ∫⁻ x, ∫⁻ θ, f (Fin.snoc x θ) ∂unifAngle ∂angles n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  let F : ℝ × (Fin n → ℝ) → ℝ≥0∞ := f ∘ e.symm
  have hF : Measurable F := hf.comp e.symm.measurable
  have he : MeasurePreserving e (angles (n + 1)) (unifAngle.prod (angles n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unifAngle) (Fin.last n)
  calc
    _ = ∫⁻ z, F z ∂unifAngle.prod (angles n) := by
      rw [← he.lintegral_comp hF]
      simp only [F, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    _ = ∫⁻ x, ∫⁻ θ, F (θ, x) ∂unifAngle ∂angles n := lintegral_prod_symm' F hF
    _ = _ := by
      simp only [F, e, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_last]
      rfl

private theorem dropLast_snoc {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) :
    dropLast (Fin.snoc x θ) = x := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) θ x i

-- The payoff takes the value one from the first exit onward.
private def stopped (a r : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ := by
  classical
  exact if Survives greedy r n x then weight a r (radiusSq (greedyPos n x)) else 1

private theorem measurable_stopped (a r : ℝ) (n : ℕ) : Measurable (stopped a r n) := by
  classical
  have hw : Measurable (weight a r) := by
    unfold weight
    fun_prop
  exact (hw.comp (measurable_radiusSq.comp (measurable_greedyPos n))).ite
    (measurableSet_survives r n) measurable_const

private theorem integral_stopped_step (a r L : ℝ) (ha : 1 ≤ a)
    (hL : ∀ p : ℝ × ℝ, L ≤ radiusSq p →
      unifAngle {θ | |radialDot p θ| < 1} ≤ ENNReal.ofReal (Real.exp (-a) / 2))
    (n : ℕ) (x : Fin n → ℝ) :
    (∫⁻ θ, stopped a r (n + 1) (Fin.snoc x θ) ∂unifAngle) ≤
      stopped a r n x + weight a r (L + 1) := by
  classical
  by_cases hx : Survives greedy r n x
  · rw [stopped, if_pos hx]
    refine (lintegral_mono (g := fun θ => weight a r (radiusSq (step (greedyPos n x) θ)))
      (fun θ => ?_)).trans (integral_weight_step a r L ha hL (greedyPos n x))
    have hp : greedyPos (n + 1) (Fin.snoc x θ) = step (greedyPos n x) θ := by
      rw [greedyPos, dropLast_snoc, Fin.snoc_last]
    rw [stopped, survives_succ, dropLast_snoc, and_iff_right hx, hp]
    split_ifs with h
    · exact le_rfl
    · rw [← weight_at_radius a r]
      exact weight_mono (by linarith) (le_of_not_gt h)
  · have hstop (θ : ℝ) : stopped a r (n + 1) (Fin.snoc x θ) = 1 := by
      rw [stopped, survives_succ, dropLast_snoc]
      simp [hx]
    simp only [hstop, lintegral_const, measure_univ, mul_one]
    rw [stopped, if_neg hx]
    exact le_self_add

private theorem integral_stopped_le (a r L : ℝ) (ha : 1 ≤ a) (hr : 0 < r) (hL₀ : 0 ≤ L)
    (hL : ∀ p : ℝ × ℝ, L ≤ radiusSq p →
      unifAngle {θ | |radialDot p θ| < 1} ≤ ENNReal.ofReal (Real.exp (-a) / 2))
    (n : ℕ) : (∫⁻ x, stopped a r n x ∂angles n) ≤
      ENNReal.ofReal (((n : ℝ) + 1) * Real.exp (a * (L + 1 - r ^ 2))) := by
  induction n with
  | zero =>
    have hstart (x : Fin 0 → ℝ) : stopped a r 0 x = weight a r 0 := by
      rw [stopped, if_pos (survives_zero r hr x)]
      simp [greedyPos, radiusSq]
    simp only [hstart, lintegral_const, measure_univ, mul_one, Nat.cast_zero, zero_add, one_mul]
    exact weight_mono (by linarith) (by linarith)
  | succ n ih =>
    rw [lintegral_snoc n _ (measurable_stopped a r (n + 1))]
    calc
      _ ≤ ∫⁻ x, stopped a r n x + weight a r (L + 1) ∂angles n :=
        lintegral_mono (integral_stopped_step a r L ha hL n)
      _ = (∫⁻ x, stopped a r n x ∂angles n) + weight a r (L + 1) := by
        rw [lintegral_add_left (measurable_stopped a r n), lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (((n : ℝ) + 1) * Real.exp (a * (L + 1 - r ^ 2))) +
          weight a r (L + 1) := add_le_add ih le_rfl
      _ = _ := by
        rw [weight, ← ENNReal.ofReal_add (by positivity) (by positivity), Nat.cast_succ]
        congr 1
        ring

private theorem survival_ge_half (a r L : ℝ) (ha : 1 ≤ a) (hr : 0 < r) (hL₀ : 0 ≤ L)
    (hL : ∀ p : ℝ × ℝ, L ≤ radiusSq p →
      unifAngle {θ | |radialDot p θ| < 1} ≤ ENNReal.ofReal (Real.exp (-a) / 2))
    (n : ℕ) (hn : ((n : ℝ) + 1) * Real.exp (a * (L + 1 - r ^ 2)) ≤ 1 / 2) :
    ENNReal.ofReal (1 / 2) ≤ angles n {x | Survives greedy r n x} := by
  let S : Set (Fin n → ℝ) := {x | Survives greedy r n x}
  have hS : MeasurableSet S := measurableSet_survives r n
  have hfail : angles n Sᶜ ≤ ENNReal.ofReal (1 / 2) := by
    calc
      _ = ∫⁻ x, Sᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂angles n := by
        rw [lintegral_indicator_const hS.compl, one_mul]
      _ ≤ ∫⁻ x, stopped a r n x ∂angles n := by
        refine lintegral_mono fun x => ?_
        change Sᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ stopped a r n x
        by_cases hx : Survives greedy r n x
        · rw [indicator_of_notMem (show x ∉ Sᶜ from fun h => h hx)]
          exact zero_le
        · rw [indicator_of_mem (show x ∈ Sᶜ from hx), stopped, if_neg hx]
      _ ≤ _ := (integral_stopped_le a r L ha hr hL₀ hL n).trans (ENNReal.ofReal_le_ofReal hn)
  have hcompl : angles n S = 1 - angles n Sᶜ := by
    simpa only [compl_compl] using (prob_compl_eq_one_sub (μ := angles n) hS.compl)
  have hhalf : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    norm_num
  change ENNReal.ofReal (1 / 2) ≤ angles n S
  rw [hcompl, ← hhalf]
  exact tsub_le_tsub_left hfail _

-- The exponential rate in the lower bound can be chosen arbitrarily large.
private theorem expectedExit_lower (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, ∀ r : ℝ, B ≤ r ^ 2 → 0 < r →
      ENNReal.ofReal (2 * Real.exp (C * r ^ 2)) ≤ expectedExit greedy r := by
  let a := C + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith
  obtain ⟨L, hL₀, hL⟩ := small_radialDot (ENNReal.ofReal (Real.exp (-a) / 2)) (by positivity)
  refine ⟨a * (L + 1) + 12, ?_⟩
  intro r hrB hr
  let e := Real.exp (C * r ^ 2)
  have he : 1 ≤ e := Real.one_le_exp (by positivity)
  let N := ⌈4 * e⌉₊
  have hNlower : 4 * e ≤ (N : ℝ) := Nat.le_ceil _
  have hNupper : (N : ℝ) < 4 * e + 1 := Nat.ceil_lt_add_one (by positivity)
  have hε : Real.exp (a * (L + 1 - r ^ 2)) ≤ e⁻¹ * Real.exp (-12) := by
    change Real.exp (a * (L + 1 - r ^ 2)) ≤ (Real.exp (C * r ^ 2))⁻¹ * Real.exp (-12)
    rw [← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [a] at hrB ⊢
    nlinarith
  have hscale : 6 * Real.exp (-12) ≤ (1 : ℝ) / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by linarith [Real.add_one_le_exp (12 : ℝ)])
  have hsurvival (t : ℕ) (ht : t ∈ Finset.range N) :
      ENNReal.ofReal (1 / 2) ≤ angles t {x | Survives greedy r t x} := by
    refine survival_ge_half a r L ha hr hL₀ hL t ?_
    have ht' : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp ht).le
    have htb : (t : ℝ) + 1 ≤ 6 * e := by linarith
    calc
      _ ≤ (6 * e) * (e⁻¹ * Real.exp (-12)) :=
        mul_le_mul htb hε (by positivity) (by linarith)
      _ = 6 * Real.exp (-12) := by
        rw [← mul_assoc, mul_assoc (6 : ℝ), mul_inv_cancel₀ (by linarith : e ≠ 0), mul_one]
      _ ≤ _ := hscale
  have hsum : ENNReal.ofReal ((N : ℝ) / 2) ≤ expectedExit greedy r := by
    calc
      _ = ∑ _t ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (f := fun _ : ℕ => (1 : ℝ) / 2)
          (fun _ _ => by norm_num)]
        congr 1
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ t ∈ Finset.range N, angles t {x | Survives greedy r t x} :=
        Finset.sum_le_sum hsurvival
      _ ≤ expectedExit greedy r := ENNReal.sum_le_tsum _
  exact (ENNReal.ofReal_le_ofReal (by linarith : 2 * e ≤ (N : ℝ) / 2)).trans hsum

end
end OMA.Mo448357

open OMA.S_mo_448357 OMA.Mo448357 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448357.main) := by
  rintro ⟨c, C, R, hc, hC, hR, hbounds⟩
  obtain ⟨B, hB⟩ := expectedExit_lower C hC
  let r := max R B + 1
  have hrR : R < r := by dsimp [r]; linarith [le_max_left R B]
  have hr₁ : 1 < r := hR.trans_lt hrR
  have hr₀ : 0 < r := by linarith
  have hrB : B ≤ r ^ 2 := by
    have hBr : B ≤ r := by dsimp [r]; linarith [le_max_right R B]
    have hrr : r ≤ r ^ 2 := by
      nlinarith [mul_nonneg hr₀.le (sub_nonneg.mpr hr₁.le)]
    exact hBr.trans hrr
  obtain ⟨hloglow, hlogup⟩ := hbounds r hrR
  let e : ℝ≥0∞ := ⨆ σ : Strategy, expectedExit σ r
  have heq : optTime r = e.toReal := rfl
  have hpos : 1 < e.toReal := (Real.log_pos_iff ENNReal.toReal_nonneg).mp (by
    rw [← heq]
    exact (mul_pos hc (sq_pos_of_pos hr₀)).trans_le hloglow)
  have hfin : e ≠ ∞ := by
    intro h
    rw [h, ENNReal.toReal_top] at hpos
    norm_num at hpos
  have hup : e.toReal ≤ Real.exp (C * r ^ 2) := by
    calc
      e.toReal = Real.exp (Real.log e.toReal) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (heq ▸ hlogup)
  have hlow : ENNReal.ofReal (2 * Real.exp (C * r ^ 2)) ≤ e :=
    (hB r hrB hr₀).trans (le_iSup (fun σ : Strategy => expectedExit σ r) greedy)
  rw [← ENNReal.ofReal_toReal hfin] at hlow
  have hlow' := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hlow
  linarith [Real.exp_pos (C * r ^ 2)]
