import OMAStatements.S_mo_155841

open Filter
open scoped ComplexConjugate Topology

private lemma factor_at_zero {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hz : f a = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = deriv f a ∧
      ∀ᶠ z in 𝓝 a, f z = (z - a) * g z := by
  have horder : (1 : ℕ∞) ≤ analyticOrderAt f a :=
    Order.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr hz)
  obtain ⟨g, hg, heq⟩ := (natCast_le_analyticOrderAt hf (n := 1)).mp (by simpa using horder)
  have heq' : f =ᶠ[𝓝 a] fun z ↦ (z - a) * g z := by
    simpa only [Filter.EventuallyEq, pow_one, smul_eq_mul] using heq
  have hd : HasDerivAt (fun z ↦ (z - a) * g z) (g a) a := by
    simpa using ((hasDerivAt_id a).sub_const a).fun_mul hg.differentiableAt.hasDerivAt
  exact ⟨g, hg, (hd.congr_of_eventuallyEq heq').deriv.symm, heq'⟩

private lemma deriv_real_of_conj {f : ℂ → ℂ}
    (hf : ∀ z, f (conj z) = conj (f z)) (x : ℝ) :
    ∃ r : ℝ, deriv f (x : ℂ) = r := by
  have h : conj ∘ f ∘ conj = f := by
    funext z
    simp [Function.comp_def, hf]
  have hd := congrFun (deriv_conj_conj (f := f)) (x : ℂ)
  rw [h] at hd
  exact Complex.conj_eq_iff_real.mp (by simpa [Function.comp_def] using hd.symm)

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  intro p hp
  let a : ℂ := p
  let f (z : ℂ) := Complex.sin ((Real.pi : ℂ) * z)
  let g (z : ℂ) := Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z)
  have ha : 0 < a.re := by
    simpa [a] using (show 0 < (p : ℝ) by exact_mod_cast hp.pos)
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hGamma : AnalyticAt ℂ Complex.Gamma a := by
    apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) _
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha)
    intro z hz
    refine (Complex.differentiableAt_Gamma z fun n heq ↦ ?_).differentiableWithinAt
    have hz' : 0 < z.re := hz
    rw [heq, Complex.neg_re, Complex.natCast_re] at hz'
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hz'
  have hf : AnalyticAt ℂ f a := by dsimp [f]; fun_prop
  have hg : AnalyticAt ℂ g a := by dsimp [g]; fun_prop
  have hf0 : f a = 0 := by
    simpa [f, a, mul_comm] using Complex.sin_nat_mul_pi p
  have hWilson : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp, neg_add_cancel]
  have hGammaValue : Complex.Gamma a = ((p - 1).factorial : ℂ) := by
    have hp' : ((p - 1 : ℕ) : ℂ) + 1 = (p : ℂ) := by
      exact_mod_cast (Nat.sub_add_cancel hp.one_lt.le)
    change Complex.Gamma (p : ℂ) = _
    rw [← hp', Complex.Gamma_nat_eq_factorial]
  have hg0 : g a = 0 := by
    obtain ⟨k, hk⟩ := hWilson
    have hk' : ((p - 1).factorial : ℂ) + 1 = (p : ℂ) * (k : ℂ) := by exact_mod_cast hk
    change _ = a * (k : ℂ) at hk'
    have harg : (Real.pi : ℂ) * (a * (k : ℂ)) / a = (k : ℂ) * Real.pi := by
      rw [mul_left_comm, mul_div_cancel_left₀ _ ha0, mul_comm]
    simpa only [g, hGammaValue, hk', harg] using Complex.sin_nat_mul_pi k
  have hf' : deriv f a ≠ 0 := by
    have hcos : Complex.cos ((Real.pi : ℂ) * a) ≠ 0 := by
      intro h
      simpa [h, show Complex.sin ((Real.pi : ℂ) * a) = 0 from hf0] using
        Complex.cos_sq_add_sin_sq ((Real.pi : ℂ) * a)
    have hd := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * a)).comp a
      ((hasDerivAt_id a).const_mul (Real.pi : ℂ))
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show deriv f a = Complex.cos ((Real.pi : ℂ) * a) * (Real.pi : ℂ) by
      simpa [f, Function.comp_def] using hd.deriv]
    exact mul_ne_zero hcos hpi
  obtain ⟨r, hr⟩ : ∃ r : ℝ, deriv f a = r := by
    simpa [a] using deriv_real_of_conj (f := f) (by
      intro z
      unfold f
      rw [← Complex.sin_conj]
      simp) (p : ℝ)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, deriv g a = s := by
    simpa [a] using deriv_real_of_conj (f := g) (by
      intro z
      unfold g
      rw [← Complex.sin_conj]
      simp [Complex.Gamma_conj]) (p : ℝ)
  obtain ⟨u, hu, hua, hfu⟩ := factor_at_zero hf hf0
  obtain ⟨v, hv, hva, hgv⟩ := factor_at_zero hg hg0
  change analyticOrderAt OMA.S_mo_155841.P a = ((2 : ℕ) : ℕ∞)
  have hP : AnalyticAt ℂ OMA.S_mo_155841.P a := (hf.pow 2).add (hg.pow 2)
  refine hP.analyticOrderAt_eq_natCast.mpr ⟨fun z ↦ u z ^ 2 + v z ^ 2, by fun_prop, ?_, ?_⟩
  · change u a ^ 2 + v a ^ 2 ≠ 0
    rw [hua, hva, hr, hs, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    have hr0 : r ≠ 0 := by
      intro h
      exact hf' (by simp [hr, h])
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr0) (sq_nonneg s)).ne'
  · filter_upwards [hfu, hgv] with z h₁ h₂
    change f z ^ 2 + g z ^ 2 = (z - a) ^ 2 • (u z ^ 2 + v z ^ 2)
    rw [h₁, h₂, smul_eq_mul]
    ring
