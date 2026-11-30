import OMAStatements.S_mo_277532
import Mathlib

namespace OMA.P_mo_277532

open Set Metric Filter Topology MeasureTheory Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- a semiconvex function on an open set is continuous there -/
lemma cont_f {Ω : Set E} {f : E → ℝ} {lam : ℝ} (hΩ : IsOpen Ω)
    (hc : ConvexOn ℝ Ω (fun x => f x + lam * ‖x‖ ^ 2)) : ContinuousOn f Ω := by
  have h1 := hc.continuousOn hΩ
  have h2 : ContinuousOn (fun x : E => lam * ‖x‖ ^ 2) Ω := by fun_prop
  exact (h1.sub h2).congr (fun x _ => by simp)

/-- local data: a descent direction with uniform rate and a local Lipschitz bound -/
lemma local_data {Ω : Set E} {f : E → ℝ} {lam : ℝ} (hΩ : IsOpen Ω)
    (hc : ConvexOn ℝ Ω (fun x => f x + lam * ‖x‖ ^ 2)) {x0 : E} (hx0 : x0 ∈ Ω)
    (hx : ¬ ∀ y ∈ Ω,
      f x0 + lam * ‖x0‖ ^ 2 + (2 * lam) * inner ℝ x0 (y - x0) ≤ f y + lam * ‖y‖ ^ 2) :
    ∃ w : E, w ≠ 0 ∧ ∃ ε > 0, ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧ ball x0 r ⊆ Ω ∧
      (∀ x ∈ ball x0 r, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f (x + s • w) ≤ f x - s * ε) ∧
      (∀ x ∈ ball x0 r, ∀ y ∈ ball x0 r, f x - f y ≤ M * ‖x - y‖) := by
  push_neg at hx
  obtain ⟨y0, hy0, hlt⟩ := hx
  obtain ⟨w0, hw0def⟩ : ∃ w0, w0 = y0 - x0 := ⟨_, rfl⟩
  have hy : y0 = x0 + w0 := by rw [hw0def]; abel
  rw [← hw0def] at hlt
  subst hy
  have hcont := cont_f hΩ hc
  have hn : ‖x0 + w0‖ ^ 2 = ‖x0‖ ^ 2 + 2 * inner ℝ x0 w0 + ‖w0‖ ^ 2 := norm_add_sq_real x0 w0
  have h0 : f (x0 + w0) + lam * ‖w0‖ ^ 2 < f x0 := by
    rw [hn] at hlt; nlinarith
  have hw0 : w0 ≠ 0 := by
    intro h; rw [h] at h0; simp at h0
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (f x0 - f (x0 + w0) - lam * ‖w0‖ ^ 2) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  have e1 : ∀ᶠ x in 𝓝 x0, x ∈ Ω := hΩ.mem_nhds hx0
  have hsh : Tendsto (fun x => x + w0) (𝓝 x0) (𝓝 (x0 + w0)) :=
    (continuous_id.add continuous_const).tendsto x0
  have e2 : ∀ᶠ x in 𝓝 x0, x + w0 ∈ Ω := hsh.eventually (hΩ.mem_nhds hy0)
  have c1 : ContinuousAt f x0 := hcont.continuousAt (hΩ.mem_nhds hx0)
  have c2 : ContinuousAt f (x0 + w0) := hcont.continuousAt (hΩ.mem_nhds hy0)
  have c3 : Tendsto (fun x => f x - f (x + w0)) (𝓝 x0) (𝓝 (f x0 - f (x0 + w0))) :=
    c1.tendsto.sub (c2.tendsto.comp hsh)
  have e3 : ∀ᶠ x in 𝓝 x0, lam * ‖w0‖ ^ 2 + ε < f x - f (x + w0) :=
    c3.eventually (lt_mem_nhds (by rw [hεdef]; linarith))
  obtain ⟨K, t, ht, hK⟩ := hc.locallyLipschitzOn hΩ hx0
  rw [hΩ.nhdsWithin_eq hx0] at ht
  have e4 : ∀ᶠ x in 𝓝 x0, x ∈ t := ht
  have e5 : ∀ᶠ x in 𝓝 x0, x ∈ ball x0 1 := ball_mem_nhds _ one_pos
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (e1.and (e2.and (e3.and (e4.and e5))))
  have hD : 0 < 2 * (|lam| * ‖w0‖ ^ 2 + 1) := by positivity
  obtain ⟨t0, ht0def⟩ : ∃ t0, t0 = min 1 (ε / (2 * (|lam| * ‖w0‖ ^ 2 + 1))) := ⟨_, rfl⟩
  have ht0 : 0 < t0 := by rw [ht0def]; exact lt_min one_pos (div_pos hε hD)
  have ht1 : t0 ≤ 1 := by rw [ht0def]; exact min_le_left _ _
  have ht2 : t0 * (2 * (|lam| * ‖w0‖ ^ 2 + 1)) ≤ ε := by
    have : t0 ≤ ε / (2 * (|lam| * ‖w0‖ ^ 2 + 1)) := by rw [ht0def]; exact min_le_right _ _
    exact (le_div_iff₀ hD).mp this
  refine ⟨t0 • w0, smul_ne_zero ht0.ne' hw0, t0 * ε / 2, by positivity, r, hr,
    K + |lam| * (2 * ‖x0‖ + 2), by positivity, fun x hx => (hball x hx).1, ?_, ?_⟩
  · intro x hx s hs0 hs1
    obtain ⟨hxΩ, hxw, hgap, -, -⟩ := hball x hx
    obtain ⟨τ, hτdef⟩ : ∃ τ, τ = s * t0 := ⟨_, rfl⟩
    have hτ0 : 0 ≤ τ := by rw [hτdef]; positivity
    have hτt : τ ≤ t0 := by rw [hτdef]; nlinarith
    have hτ1 : τ ≤ 1 := by linarith
    have hcv := hc.2 hxΩ hxw (by linarith : 0 ≤ 1 - τ) hτ0 (by ring : 1 - τ + τ = 1)
    have hpt : (1 - τ) • x + τ • (x + w0) = x + τ • w0 := by
      rw [smul_add, sub_smul, one_smul]; abel
    simp only [smul_eq_mul] at hcv
    rw [hpt] at hcv
    have n1 : ‖x + τ • w0‖ ^ 2 = ‖x‖ ^ 2 + 2 * (τ * inner ℝ x w0) + τ ^ 2 * ‖w0‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have n2 := norm_add_sq_real x w0
    rw [n1, n2] at hcv
    have hsm : s • t0 • w0 = τ • w0 := by rw [smul_smul, hτdef]
    rw [hsm]
    have hc0 : 0 ≤ ‖w0‖ ^ 2 := by positivity
    have h3 : |lam| * ‖w0‖ ^ 2 * t0 ≤ ε / 2 := by nlinarith [abs_nonneg lam]
    have hneg : -lam ≤ |lam| := neg_le_abs lam
    have q1 : -(lam * τ ^ 2 * ‖w0‖ ^ 2) ≤ τ * (ε / 2) := by
      calc -(lam * τ ^ 2 * ‖w0‖ ^ 2) = (-lam) * ‖w0‖ ^ 2 * τ * τ := by ring
        _ ≤ |lam| * ‖w0‖ ^ 2 * τ * τ := by gcongr
        _ ≤ |lam| * ‖w0‖ ^ 2 * t0 * τ := by gcongr
        _ ≤ (ε / 2) * τ := by gcongr
        _ = τ * (ε / 2) := by ring
    have q2 := mul_le_mul_of_nonneg_left hgap.le hτ0
    have q3 : s * (t0 * ε / 2) = τ * (ε / 2) := by rw [hτdef]; ring
    rw [q3]
    nlinarith
  · intro x hx y hy
    obtain ⟨-, -, -, hxt, hx1⟩ := hball x hx
    obtain ⟨-, -, -, hyt, hy1⟩ := hball y hy
    have hg := hK.dist_le_mul x hxt y hyt
    rw [Real.dist_eq, dist_eq_norm] at hg
    have hg' := (le_abs_self _).trans hg
    rw [mem_ball, dist_eq_norm] at hx1 hy1
    have hxn : ‖x‖ ≤ ‖x0‖ + 1 := by
      have h := norm_le_norm_add_norm_sub' x x0; linarith
    have hyn : ‖y‖ ≤ ‖x0‖ + 1 := by
      have h := norm_le_norm_add_norm_sub' y x0; linarith
    have hd : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    have q : -(lam * (‖x‖ ^ 2 - ‖y‖ ^ 2)) ≤ |lam| * (2 * ‖x0‖ + 2) * ‖x - y‖ := by
      calc -(lam * (‖x‖ ^ 2 - ‖y‖ ^ 2)) ≤ |lam * (‖x‖ ^ 2 - ‖y‖ ^ 2)| := neg_le_abs _
        _ = |lam| * |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
          rw [abs_mul, show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) by ring, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
          ring
        _ ≤ |lam| * ‖x - y‖ * (2 * ‖x0‖ + 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (by linarith)
            (by positivity) (by positivity)
        _ = |lam| * (2 * ‖x0‖ + 2) * ‖x - y‖ := by ring
    nlinarith

/-- two points of one level set near x0 are controlled by the part of their difference
transversal to the descent direction -/
lemma anti {f : E → ℝ} {x0 w : E} {ε r M c : ℝ} (hw : w ≠ 0) (hε : 0 < ε) (hM : 0 ≤ M)
    (hD : ∀ x ∈ ball x0 r, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f (x + s • w) ≤ f x - s * ε)
    (hL : ∀ x ∈ ball x0 r, ∀ y ∈ ball x0 r, f x - f y ≤ M * ‖x - y‖)
    {x x' : E} (hx : x ∈ ball x0 (min r ‖w‖ / 8)) (hx' : x' ∈ ball x0 (min r ‖w‖ / 8))
    (hfx : f x = c) (hfx' : f x' = c) (s : ℝ) (u : E) (hz : x' - x = s • w + u)
    (hu : ‖u‖ ≤ ‖x' - x‖) : ‖x' - x‖ ≤ (M * ‖w‖ / ε + 1) * ‖u‖ := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min r ‖w‖ / 8 := ⟨_, rfl⟩
  rw [← hρdef] at hx hx'
  have hρr : 8 * ρ ≤ r := by rw [hρdef]; linarith [min_le_left r ‖w‖]
  have hρw : 8 * ρ ≤ ‖w‖ := by rw [hρdef]; linarith [min_le_right r ‖w‖]
  rw [mem_ball, dist_eq_norm] at hx hx'
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hx
  have hzn : ‖x' - x‖ < 2 * ρ := by
    have h1 : x' - x = (x' - x0) - (x - x0) := by abel
    have h2 := norm_sub_le (x' - x0) (x - x0)
    rw [h1]; linarith
  have hsw : |s| * ‖w‖ ≤ 2 * ‖x' - x‖ := by
    have h1 : s • w = (x' - x) - u := by rw [hz]; abel
    have h2 := norm_sub_le (x' - x) u
    rw [← h1, norm_smul, Real.norm_eq_abs] at h2
    linarith
  have hs1 : |s| ≤ 1 := by
    by_contra h
    push_neg at h
    nlinarith
  have hxr : x ∈ ball x0 r := by rw [mem_ball, dist_eq_norm]; linarith
  have hxr' : x' ∈ ball x0 r := by rw [mem_ball, dist_eq_norm]; linarith
  have key : |s| * ε ≤ M * ‖u‖ := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs] at hs1 hsw ⊢
      have hp : x + s • w = x' - u := by
        have : x' = x + (s • w + u) := by rw [← hz]; abel
        rw [this]; abel
      have hpr : x' - u ∈ ball x0 r := by
        rw [← hp, mem_ball, dist_eq_norm]
        have h1 : x + s • w - x0 = (x - x0) + s • w := by abel
        have h2 := norm_add_le (x - x0) (s • w)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] at h2
        rw [h1]; linarith
      have d := hD x hxr s hs hs1
      rw [hp] at d
      have l := hL x' hxr' (x' - u) hpr
      have : x' - (x' - u) = u := by abel
      rw [this] at l
      linarith
    · rw [abs_of_nonpos hs] at hs1 hsw ⊢
      have hp : x' + (-s) • w = x + u := by
        have : x' = x + (s • w + u) := by rw [← hz]; abel
        rw [this, neg_smul]; abel
      have hpr : x + u ∈ ball x0 r := by
        rw [← hp, mem_ball, dist_eq_norm]
        have h1 : x' + (-s) • w - x0 = (x' - x0) + (-s) • w := by abel
        have h2 := norm_add_le (x' - x0) ((-s) • w)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ -s)] at h2
        rw [h1]; linarith
      have d := hD x' hxr' (-s) (by linarith) hs1
      rw [hp] at d
      have l := hL x hxr (x + u) hpr
      have : x - (x + u) = -u := by abel
      rw [this, norm_neg] at l
      linarith
  have hs2 : |s| ≤ M * ‖u‖ / ε := (le_div_iff₀ hε).mpr key
  have h3 := norm_add_le (s • w) u
  rw [← hz, norm_smul, Real.norm_eq_abs] at h3
  calc ‖x' - x‖ ≤ |s| * ‖w‖ + ‖u‖ := h3
    _ ≤ M * ‖u‖ / ε * ‖w‖ + ‖u‖ := by gcongr
    _ = (M * ‖w‖ / ε + 1) * ‖u‖ := by ring

/-- decomposition along w and the orthogonal complement -/
lemma proj_decomp (w z : E) :
    ∃ s : ℝ, z = s • w + (((ℝ ∙ w)ᗮ.orthogonalProjectionOnto z : (ℝ ∙ w)ᗮ) : E) := by
  have h := (ℝ ∙ w)ᗮ.sub_starProjection_mem_orthogonal z
  rw [Submodule.orthogonal_orthogonal] at h
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h
  refine ⟨s, ?_⟩
  rw [hs, Submodule.starProjection_apply]
  abel

lemma proj_norm (w z : E) :
    ‖(((ℝ ∙ w)ᗮ.orthogonalProjectionOnto z : (ℝ ∙ w)ᗮ) : E)‖ ≤ ‖z‖ := by
  have h1 := ((ℝ ∙ w)ᗮ.orthogonalProjectionOnto).le_opNorm z
  have h2 := Submodule.orthogonalProjectionOnto_norm_le (ℝ ∙ w)ᗮ
  rw [← Submodule.coe_norm]
  nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_right h2 (norm_nonneg z)]

variable [MeasurableSpace E] [BorelSpace E]

/-- local finiteness of the Hausdorff measure of the level set -/
lemma loc_fin {m : ℕ} (hm : finrank ℝ E = m + 1) {Ω : Set E} {f : E → ℝ} {lam : ℝ}
    (hΩ : IsOpen Ω) (hc : ConvexOn ℝ Ω (fun x => f x + lam * ‖x‖ ^ 2)) {x0 : E} (hx0 : x0 ∈ Ω)
    (hx : ¬ ∀ y ∈ Ω,
      f x0 + lam * ‖x0‖ ^ 2 + (2 * lam) * inner ℝ x0 (y - x0) ≤ f y + lam * ‖y‖ ^ 2)
    (c : ℝ) :
    ∃ U ∈ 𝓝 x0, Measure.hausdorffMeasure (m : ℝ) ((Ω ∩ f ⁻¹' {c}) ∩ U) < ⊤ := by
  obtain ⟨w, hw, ε, hε, r, hr, M, hM, -, hD, hL⟩ := local_data hΩ hc hx0 hx
  haveI : Fact (finrank ℝ E = m + 1) := ⟨hm⟩
  have hK : finrank ℝ (ℝ ∙ w)ᗮ = m := Submodule.finrank_orthogonal_span_singleton hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hρ : 0 < min r ‖w‖ / 8 := by have := lt_min hr hwpos; linarith
  refine ⟨ball x0 (min r ‖w‖ / 8), ball_mem_nhds _ hρ, ?_⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = (Ω ∩ f ⁻¹' {c}) ∩ ball x0 (min r ‖w‖ / 8) := ⟨_, rfl⟩
  rw [← hAdef]
  obtain ⟨P, hPdef⟩ : ∃ P, P = (ℝ ∙ w)ᗮ.orthogonalProjectionOnto := ⟨_, rfl⟩
  have hC : 0 ≤ M * ‖w‖ / ε + 1 := by positivity
  have hanti : ∀ x ∈ A, ∀ x' ∈ A, ‖x' - x‖ ≤ (M * ‖w‖ / ε + 1) * ‖P x' - P x‖ := by
    intro x hxA x' hxA'
    rw [hAdef] at hxA hxA'
    obtain ⟨s, hs⟩ := proj_decomp w (x' - x)
    have hn := proj_norm w (x' - x)
    have := anti hw hε hM hD hL hxA.2 hxA'.2 hxA.1.2 hxA'.1.2 s _ hs hn
    rw [← Submodule.coe_norm, ← hPdef, map_sub] at this
    exact this
  have hq : LipschitzOnWith (Real.toNNReal (M * ‖w‖ / ε + 1)) (Function.invFunOn P A) (P '' A) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have ha1 := Function.invFunOn_mem ha
    have ha2 := Function.invFunOn_eq ha
    have hb1 := Function.invFunOn_mem hb
    have hb2 := Function.invFunOn_eq hb
    have := hanti _ hb1 _ ha1
    rw [ha2, hb2] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC]
    exact this
  have hsub : A ⊆ Function.invFunOn P A '' (P '' A) := by
    intro x hxA
    have ha : P x ∈ P '' A := ⟨x, hxA, rfl⟩
    refine ⟨P x, ha, ?_⟩
    have ha1 := Function.invFunOn_mem ha
    have ha2 := Function.invFunOn_eq ha
    have := hanti _ hxA _ ha1
    rw [ha2, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hbdd : Bornology.IsBounded (P '' A) := by
    apply P.lipschitz.isBounded_image
    rw [hAdef]
    exact isBounded_ball.subset inter_subset_right
  haveI : Measure.IsAddHaarMeasure
      (Measure.hausdorffMeasure (m : ℝ) : Measure (ℝ ∙ w)ᗮ) := by
    rw [← hK]; infer_instance
  have hfin : Measure.hausdorffMeasure (m : ℝ) (P '' A) < ⊤ := hbdd.measure_lt_top
  have h1 := hq.hausdorffMeasure_image_le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  calc Measure.hausdorffMeasure (m : ℝ) A
      ≤ Measure.hausdorffMeasure (m : ℝ) (Function.invFunOn P A '' (P '' A)) := measure_mono hsub
    _ ≤ _ := h1
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg m) ENNReal.coe_ne_top) hfin

/-- the level set projects onto a neighbourhood in the hyperplane, so its dimension is at
least m -/
lemma dim_ge {m : ℕ} (hm : finrank ℝ E = m + 1) {Ω : Set E} {f : E → ℝ} {lam : ℝ}
    (hΩ : IsOpen Ω) (hc : ConvexOn ℝ Ω (fun x => f x + lam * ‖x‖ ^ 2)) {x1 : E} (hx1 : x1 ∈ Ω)
    (hx : ¬ ∀ y ∈ Ω,
      f x1 + lam * ‖x1‖ ^ 2 + (2 * lam) * inner ℝ x1 (y - x1) ≤ f y + lam * ‖y‖ ^ 2) :
    (m : ENNReal) ≤ dimH (Ω ∩ f ⁻¹' {f x1}) := by
  obtain ⟨w, hw, ε, hε, r, hr, M, hM, hsubΩ, hD, hL⟩ := local_data hΩ hc hx1 hx
  haveI : Fact (finrank ℝ E = m + 1) := ⟨hm⟩
  have hK : finrank ℝ (ℝ ∙ w)ᗮ = m := Submodule.finrank_orthogonal_span_singleton hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hcont := cont_f hΩ hc
  obtain ⟨P, hPdef⟩ : ∃ P, P = (ℝ ∙ w)ᗮ.orthogonalProjectionOnto := ⟨_, rfl⟩
  have hPw : P w = 0 := by
    rw [hPdef]; exact Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero w
  obtain ⟨s0, hs0def⟩ : ∃ s0, s0 = min 1 (r / (4 * ‖w‖)) := ⟨_, rfl⟩
  have hs0 : 0 < s0 := by rw [hs0def]; exact lt_min one_pos (by positivity)
  have hs01 : s0 ≤ 1 := by rw [hs0def]; exact min_le_left _ _
  have hs0w : s0 * ‖w‖ ≤ r / 4 := by
    have h : s0 ≤ r / (4 * ‖w‖) := by rw [hs0def]; exact min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * ‖w‖)).mp h
    linarith
  have hnsw : ‖s0 • w‖ = s0 * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
  have ha : x1 + s0 • w ∈ ball x1 r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnsw]; linarith
  have hb : x1 - s0 • w ∈ ball x1 r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnsw]; linarith
  have fa : f (x1 + s0 • w) < f x1 := by
    have := hD x1 (mem_ball_self hr) s0 hs0.le hs01
    nlinarith
  have fb : f x1 < f (x1 - s0 • w) := by
    have := hD _ hb s0 hs0.le hs01
    rw [sub_add_cancel] at this
    nlinarith
  have ta : Tendsto (fun u : E => x1 + s0 • w + u) (𝓝 0) (𝓝 (x1 + s0 • w)) :=
    (continuous_const.add continuous_id).tendsto' 0 _ (by simp)
  have tb : Tendsto (fun u : E => x1 - s0 • w + u) (𝓝 0) (𝓝 (x1 - s0 • w)) :=
    (continuous_const.add continuous_id).tendsto' 0 _ (by simp)
  have ea : ∀ᶠ u in 𝓝 (0 : E), f (x1 + s0 • w + u) < f x1 :=
    ((hcont.continuousAt (hΩ.mem_nhds (hsubΩ ha))).tendsto.comp ta).eventually
      (gt_mem_nhds fa)
  have eb : ∀ᶠ u in 𝓝 (0 : E), f x1 < f (x1 - s0 • w + u) :=
    ((hcont.continuousAt (hΩ.mem_nhds (hsubΩ hb))).tendsto.comp tb).eventually
      (lt_mem_nhds fb)
  have ec : ∀ᶠ u in 𝓝 (0 : E), u ∈ ball (0 : E) (r / 4) := ball_mem_nhds _ (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (ea.and (eb.and ec))
  have hcover : ball (P x1) δ ⊆ P '' (Ω ∩ f ⁻¹' {f x1}) := by
    intro v hv
    obtain ⟨u, hudef⟩ : ∃ u : E, u = ((v - P x1 : (ℝ ∙ w)ᗮ) : E) := ⟨_, rfl⟩
    have hun : u ∈ ball (0 : E) δ := by
      rw [mem_ball_zero_iff, hudef, ← Submodule.coe_norm, ← dist_eq_norm]; exact hv
    obtain ⟨h1, h2, h3⟩ := hball u hun
    rw [mem_ball_zero_iff] at h3
    have hmem : ∀ τ ∈ Icc (-s0) s0, x1 + u + τ • w ∈ ball x1 r := by
      intro τ hτ
      rw [mem_ball, dist_eq_norm]
      have e : x1 + u + τ • w - x1 = u + τ • w := by abel
      have h4 := norm_add_le u (τ • w)
      rw [norm_smul, Real.norm_eq_abs] at h4
      have h5 : |τ| ≤ s0 := abs_le.mpr hτ
      have h6 : |τ| * ‖w‖ ≤ s0 * ‖w‖ := by gcongr
      rw [e]; linarith
    have hco : ContinuousOn (fun τ : ℝ => f (x1 + u + τ • w)) (Icc (-s0) s0) := by
      apply hcont.comp (by fun_prop : Continuous fun τ : ℝ => x1 + u + τ • w).continuousOn
      intro τ hτ
      exact hsubΩ (hmem τ hτ)
    have hiv := intermediate_value_Icc' (by linarith : -s0 ≤ s0) hco
    have hcin : f x1 ∈ Icc (f (x1 + u + s0 • w)) (f (x1 + u + (-s0) • w)) := by
      have e1 : x1 + u + s0 • w = x1 + s0 • w + u := by abel
      have e2 : x1 + u + (-s0) • w = x1 - s0 • w + u := by rw [neg_smul]; abel
      rw [e1, e2]
      exact ⟨h1.le, h2.le⟩
    obtain ⟨τ, hτ, hτc⟩ := hiv hcin
    refine ⟨x1 + u + τ • w, ⟨hsubΩ (hmem τ hτ), hτc⟩, ?_⟩
    have hPu : P u = v - P x1 := by
      rw [hudef, hPdef]; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
    rw [map_add, map_add, map_smul, hPw, hPu]
    simp
  have d1 : dimH (ball (P x1) δ) = (m : ENNReal) := by
    rw [Real.dimH_of_mem_nhds (ball_mem_nhds _ hδ), hK]
  calc (m : ENNReal) = dimH (ball (P x1) δ) := d1.symm
    _ ≤ dimH (P '' (Ω ∩ f ⁻¹' {f x1})) := dimH_mono hcover
    _ ≤ dimH (Ω ∩ f ⁻¹' {f x1}) := P.lipschitz.dimH_image_le _

end OMA.P_mo_277532

theorem OMA.solution : type_of% @OMA.S_mo_277532.main := by
  intro n hn Ω f lam hΩ hc hnc c hne
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]; omega
  have hB : ∀ x ∈ Ω, ∃ U ∈ nhds x,
      MeasureTheory.Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)
        ((Ω ∩ f ⁻¹' {c}) ∩ U) < ⊤ :=
    fun x hx => OMA.P_mo_277532.loc_fin hm hΩ hc hx (hnc x hx) c
  refine ⟨le_antisymm ?_ ?_, hB⟩
  · by_contra hlt
    push_neg at hlt
    obtain ⟨x, hxL, hx⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hlt
    obtain ⟨U, hU, hfin⟩ := hB x hxL.1
    have h1 := hx _ (inter_mem_nhdsWithin (Ω ∩ f ⁻¹' {c}) hU)
    have h2 : dimH ((Ω ∩ f ⁻¹' {c}) ∩ U) ≤ (((n - 1 : ℕ) : NNReal) : ENNReal) := by
      apply dimH_le_of_hausdorffMeasure_ne_top
      rw [NNReal.coe_natCast]
      exact hfin.ne
    rw [ENNReal.coe_natCast] at h2
    exact absurd h1 (not_lt.mpr h2)
  · obtain ⟨x1, hx1Ω, hx1c⟩ := hne
    have hfc : f x1 = c := hx1c
    have := OMA.P_mo_277532.dim_ge hm hΩ hc hx1Ω (hnc x1 hx1Ω)
    rw [hfc] at this
    exact this
