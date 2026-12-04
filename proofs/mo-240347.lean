import OMAStatements.S_mo_240347

open OMA.S_mo_240347
open MeasureTheory Set
open scoped NNReal

noncomputable def mo240347Payoff (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1

lemma mo240347Regular (f : ℝ → ℝ) (hf : Monotone f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hn : ∀ x < 0, f x = f 0)
    (hp : ∀ x > 0, f x = f 1) : Regular f := by
  classical
  refine ⟨⟨0, 1, hb⟩, ?_, ⟨{0}, 0, ?_⟩⟩
  · have hv : BoundedVariationOn f univ :=
      (hf.monotoneOn univ).boundedVariationOn (C := 1) fun x _ => by
        rw [abs_of_nonneg (hb x).1]
        exact (hb x).2
    exact hv.locallyBoundedVariationOn
  · intro a b hd x hx y hy
    have hz : (0 : ℝ) ∉ Icc a b := by
      intro h
      exact (Set.disjoint_left.mp hd) h (by simp)
    have hxy : f x = f y := by
      by_cases ha : 0 < a
      · exact (hp x (ha.trans_le hx.1)).trans (hp y (ha.trans_le hy.1)).symm
      · have hb' : b < 0 := lt_of_not_ge fun h => hz ⟨le_of_not_gt ha, h⟩
        exact (hn x (hx.2.trans_lt hb')).trans (hn y (hy.2.trans_lt hb')).symm
    rw [hxy]
    simp

def mo240347Path (x : ℝ) : Path :=
  ContinuousMap.const ℝ≥0 x

noncomputable def mo240347Law (x : ℝ) : Measure Path :=
  Measure.dirac (mo240347Path x)

lemma mo240347LawAE (x : ℝ) : ∀ᵐ ω ∂mo240347Law x, ω = mo240347Path x := by
  rw [mo240347Law, ae_dirac_eq]
  simp

lemma mo240347Diffusion (x : ℝ) :
    DiffusionLaw (fun _ => 0) (fun _ => 0) x (mo240347Law x) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mo240347Law
    infer_instance
  · filter_upwards [mo240347LawAE x] with ω hω
    simp [hω, mo240347Path]
  · intro f _ _ s t _ A _
    trans ∫ ω in A, (0 : ℝ) ∂mo240347Law x
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := A) (mo240347LawAE x)] with ω hω
      simp [hω, mo240347Path, generator]
    · simp

lemma mo240347Value (x : ℝ) : value mo240347Law 1 mo240347Payoff x = mo240347Payoff x := by
  rw [value, mo240347Law, integral_dirac]
  change (∫ t in Ioi (0 : ℝ), Real.exp (-(1 : ℝ) * t) * mo240347Payoff x) = mo240347Payoff x
  rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240347.main) := by
  intro h
  have hc : Regular (fun _ => (0 : ℝ)) :=
    mo240347Regular _ (fun _ _ _ => le_rfl) (by intro x; norm_num)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hf : Regular mo240347Payoff := by
    apply mo240347Regular
    · intro x y hxy
      by_cases hy : y ≤ 0
      · simp [mo240347Payoff, hxy.trans hy, hy]
      · by_cases hx : x ≤ 0 <;> simp [mo240347Payoff, hx, hy]
    · intro x
      by_cases hx : x ≤ 0 <;> simp [mo240347Payoff, hx]
    · intro x hx
      simp [mo240347Payoff, hx.le]
    · intro x hx
      simp [mo240347Payoff, not_le.mpr hx]
  have hv := h (fun _ => 0) (fun _ => 0) mo240347Payoff mo240347Law 1
    hc hc hf mo240347Diffusion zero_lt_one
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp (hv.continuousAt (x := 0)) 1 zero_lt_one
  have hx : 0 < δ / 2 := by linarith
  have hd : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith
  have hbad := hdist hd
  norm_num [mo240347Value, mo240347Payoff, not_le.mpr hx, Real.dist_eq] at hbad
