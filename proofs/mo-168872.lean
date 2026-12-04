import OMAStatements.S_mo_168872

open OMA.S_mo_168872

namespace OMA.S_mo_168872

lemma gaugeExpHasDerivAt (b c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t - b * t ^ 2))
      (Real.exp (c * x - b * x ^ 2) * (c - 2 * b * x)) x := by
  have h := (((hasDerivAt_id x).const_mul c).sub
    (((hasDerivAt_id x).pow 2).const_mul b)).exp
  convert h using 1 <;> simp [id]
  ring

lemma scaleHasDerivAt {u : ℝ → ℝ} {s x : ℝ}
    (hu : DifferentiableAt ℝ u (s * x)) :
    HasDerivAt (fun t => u (s * t)) (s * deriv u (s * x)) x := by
  simpa [Function.comp_def, id, mul_comm] using
    hu.hasDerivAt.comp x ((hasDerivAt_id x).const_mul s)

lemma gaugeDeriv {u : ℝ → ℝ} {s x : ℝ} (b c : ℝ)
    (hu : DifferentiableAt ℝ u (s * x)) :
    deriv (fun t => Real.exp (c * t - b * t ^ 2) * u (s * t)) x =
      Real.exp (c * x - b * x ^ 2) *
        ((c - 2 * b * x) * u (s * x) + s * deriv u (s * x)) := by
  have h := ((gaugeExpHasDerivAt b c x).mul (scaleHasDerivAt hu)).deriv
  change deriv (fun t => Real.exp (c * t - b * t ^ 2) * u (s * t)) x = _ at h
  rw [h]
  ring

lemma gaugeSecondDeriv {u : ℝ → ℝ} {s x : ℝ} (b c : ℝ)
    (hs : 0 < s) (hx : 0 < x)
    (hu : ∀ z > 0, DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ (deriv u) z) :
    deriv (deriv (fun t => Real.exp (c * t - b * t ^ 2) * u (s * t))) x =
      Real.exp (c * x - b * x ^ 2) *
        (((c - 2 * b * x) ^ 2 - 2 * b) * u (s * x) +
          2 * (c - 2 * b * x) * s * deriv u (s * x) +
          s ^ 2 * deriv (deriv u) (s * x)) := by
  have h₀ : HasDerivAt (fun t : ℝ => c - 2 * b * t) (-(2 * b)) x := by
    have h := (hasDerivAt_const x c).sub ((hasDerivAt_id x).const_mul (2 * b))
    change HasDerivAt (fun t : ℝ => c - 2 * b * t) (0 - 2 * b * 1) x at h
    simpa only [mul_one, zero_sub] using h
  have h₁ := scaleHasDerivAt (hu _ (mul_pos hs hx)).1
  have h₂ := scaleHasDerivAt (hu _ (mul_pos hs hx)).2
  have hd := (gaugeExpHasDerivAt b c x).mul ((h₀.mul h₁).add (h₂.const_mul s))
  have he : deriv (fun t => Real.exp (c * t - b * t ^ 2) * u (s * t)) =ᶠ[nhds x]
      (fun t => Real.exp (c * t - b * t ^ 2) *
        ((c - 2 * b * t) * u (s * t) + s * deriv u (s * t))) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact gaugeDeriv b c (hu _ (mul_pos hs hy)).1
  rw [(hd.congr_of_eventuallyEq he).deriv]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

end OMA.S_mo_168872

theorem OMA.solution : type_of% @OMA.S_mo_168872.main := by
  intro α β κ σ lam hα _hβ hκ hσ
  let r : ℝ := -(2 * α * κ / σ)
  let p : ℝ := β * κ / σ
  let L : ℝ := lam ^ 2 / σ
  have hr : 0 < r := by
    dsimp [r]
    exact neg_pos.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hα) hκ) hσ)
  let s := Real.sqrt r
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr.le
  let b := r / 2
  let c := 4 * L * α ^ 2 / r - p
  let δ := -(2 * c + p) / s
  let A := (c * (c + p) - r - 4 * L * β * α) / s ^ 2
  let q := (-r - L * β ^ 2) / s
  have hb : 2 * b = r := by
    dsimp [b]
    ring
  have hc : r * (c + p) = 4 * L * α ^ 2 := by
    calc
      r * (c + p) = (4 * L * α ^ 2 / r) * r := by
        dsimp [c]
        ring
      _ = _ := div_mul_cancel₀ _ hr.ne'
  have hδ : s * δ = -(2 * c + p) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hs.ne'
  have hA : s ^ 2 * A = c * (c + p) - r - 4 * L * β * α := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')
  have hq : s * q = -r - L * β ^ 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hs.ne'
  refine ⟨s, b, c, δ, A, q, hs, ?_⟩
  intro u hu x hx
  have hp : x * (β - 2 * α * x) * κ / σ = x * (p + r * x) := by
    dsimp [p, r]
    ring
  have hL : (2 * α * κ - lam ^ 2 * (β - 2 * α * x) ^ 2) / σ =
      -r - L * (β - 2 * α * x) ^ 2 := by
    dsimp [r, L]
    ring
  simp only [eigenOperator, heunOperator]
  rw [gaugeSecondDeriv b c hs hx hu, gaugeDeriv b c (hu _ (mul_pos hs hx)).1,
    hp, hL, hb]
  generalize Real.exp (c * x - b * x ^ 2) = E
  generalize u (s * x) = U
  generalize deriv u (s * x) = V
  generalize deriv (deriv u) (s * x) = W
  calc
    _ = E * (s ^ 2 * x * W + s * x * (2 * c + p - r * x) * V +
          ((c * (c + p) - r - 4 * L * β * α) * x +
            (4 * L * α ^ 2 - r * (c + p)) * x ^ 2 + r + L * β ^ 2) * U) := by ring
    _ = E * (s ^ 2 * x * W + s * x * (-(s * δ) - s ^ 2 * x) * V +
          ((s ^ 2 * A) * x - s * q) * U) := by
      rw [hc, hδ, hA, hq, hs2]
      ring
    _ = _ := by ring
