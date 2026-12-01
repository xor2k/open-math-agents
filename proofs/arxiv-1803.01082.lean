import OMAStatements.S_arxiv_1803_01082

open MeasureTheory Set

namespace OMA.P_arxiv_1803_01082

open OMA.S_arxiv_1803_01082

private lemma integrable_momentDensity {r : ℝ} (hr : 0 < r) (k : ℕ) :
    IntegrableOn (momentDensity r k) (Ioi 0) := by
  change Integrable (fun x : ℝ => r * (x ^ k * Real.exp (-(r * x))))
    (volume.restrict (Ioi 0))
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos hr
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using h.const_mul r

private lemma integral_momentDensity {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫ x in Ioi 0, momentDensity r k x) = (k.factorial : ℝ) / r ^ k := by
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hg
  rw [← Nat.cast_succ, Real.rpow_natCast] at hg
  simp only [momentDensity, integral_const_mul]
  rw [hg, one_div, inv_pow, pow_succ]
  field_simp [hr.ne']

private lemma moment_eq {p r s : ℝ} (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    moment p r s k =
      p * ((k.factorial : ℝ) / r ^ k) + (1 - p) * ((k.factorial : ℝ) / s ^ k) := by
  unfold moment
  rw [integral_add ((integrable_momentDensity hr k).const_mul p)
    ((integrable_momentDensity hs k).const_mul (1 - p)), integral_const_mul, integral_const_mul,
    integral_momentDensity hr, integral_momentDensity hs]

private lemma moments_of_parameters {p r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hmix : p * s + (1 - p) * r = r * s) (hsum : r + s = 1 + 2 * (r * s)) :
    moment p r s 1 = 1 ∧ moment p r s 2 = 4 := by
  constructor
  · rw [moment_eq hr hs]
    norm_num
    field_simp [hr.ne', hs.ne']
    linear_combination hmix
  · have hsecond : p * s ^ 2 + (1 - p) * r ^ 2 = 2 * (r * s) ^ 2 := by
      calc
        _ = (r + s) * (p * s + (1 - p) * r) - r * s := by ring
        _ = _ := by rw [hmix, hsum]; ring
    rw [moment_eq hr hs]
    norm_num [Nat.factorial]
    field_simp [hr.ne', hs.ne']
    linear_combination 2 * hsecond

end OMA.P_arxiv_1803_01082

open OMA.S_arxiv_1803_01082 OMA.P_arxiv_1803_01082 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  intro a b p c d q θ
  have hlower : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hupper : Real.sqrt 2 < (3 / 2 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hθ : 0 < θ := by dsimp only [θ]; norm_num
  have ha : θ < a := by dsimp only [θ, a]; linarith only [hupper]
  have hb : θ < b := by dsimp only [θ, b]; linarith only [hlower]
  have hc : θ < c := by dsimp only [θ, c]; linarith only [hupper]
  have hd : θ < d := by dsimp only [θ, d]; linarith only [hlower]
  have ha0 := hθ.trans ha
  have hb0 := hθ.trans hb
  have hc0 := hθ.trans hc
  have hd0 := hθ.trans hd
  have hsumAB : a + b = 1 + 2 * (a * b) := by
    dsimp only [a, b]
    nlinarith only [hsquare]
  have hsumCD : c + d = 1 + 2 * (c * d) := by
    dsimp only [c, d]
    nlinarith only [hsquare]
  have hmixAB : p * b + (1 - p) * a = a * b := by
    dsimp only [p, a, b]
    nlinarith only [hsquare]
  have hmixCD : q * d + (1 - q) * c = c * d := by
    dsimp only [q, c, d]
    nlinarith only [hsquare]
  obtain ⟨hmAB₁, hmAB₂⟩ := moments_of_parameters ha0 hb0 hmixAB hsumAB
  obtain ⟨hmCD₁, hmCD₂⟩ := moments_of_parameters hc0 hd0 hmixCD hsumCD
  have hprod : c * d < a * b := by
    dsimp only [a, b, c, d]
    nlinarith only [hlower, hsquare]
  have hdenAB : 0 < 2 * (θ + (1 + 2 * (a * b)) - 1) := by
    nlinarith only [hθ, mul_pos ha0 hb0]
  have hdenCD : 0 < 2 * (θ + (1 + 2 * (c * d)) - 1) := by
    nlinarith only [hθ, mul_pos hc0 hd0]
  have hrate : rateFormula θ a b < rateFormula θ c d := by
    simp only [rateFormula, add_assoc θ a b, add_assoc θ c d, hsumAB, hsumCD]
    rw [div_lt_div_iff₀ hdenAB hdenCD]
    linear_combination 2 * θ ^ 2 * hprod
  refine ⟨hθ, ha, hb, hc, hd, ?_, ?_, ?_, ?_, hmAB₁, hmCD₁, hmAB₂, hmCD₂, hrate.ne⟩ <;>
    dsimp only [p, q] <;> linarith only [hlower, hupper]
