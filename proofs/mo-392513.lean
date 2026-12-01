import OMAStatements.S_mo_392513

/-!
The fourth harmonic Gaussian theta series has weight five under inversion.
Its Mellin transform gives the entire factor with reflection about one half.
-/

noncomputable section

open Complex Filter Asymptotics Set MeasureTheory OMA.S_mo_392513
open scoped Topology ComplexConjugate Real

namespace OMA.GaussianTheta392513

private def rate (n : ℤ) : ℝ := -π * (n : ℝ) ^ 2
private def momentTerm (k : ℕ) (n : ℤ) (t : ℝ) : ℝ :=
  rate n ^ k * Real.exp (rate n * t)
private def moment (k : ℕ) (t : ℝ) : ℝ := ∑' n : ℤ, momentTerm k n t

private lemma moment_norm_summable (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => ‖momentTerm k n t‖) := by
  refine ((summable_pow_mul_jacobiTheta₂_term_bound 0 ht (2 * k)).mul_left (π ^ k)).congr ?_
  intro n
  simp only [momentTerm, rate, norm_mul, norm_pow, Real.norm_eq_abs, abs_neg,
    abs_of_pos Real.pi_pos, Int.cast_abs, Real.abs_exp, mul_pow, pow_mul]
  ring_nf

private lemma moment_summable (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => momentTerm k n t) :=
  (moment_norm_summable k ht).of_norm

private lemma moment_norm_mono (k : ℕ) (n : ℤ) {t u : ℝ} (h : t ≤ u) :
    ‖momentTerm k n u‖ ≤ ‖momentTerm k n t‖ := by
  simp only [momentTerm, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  have hr : rate n ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h hr)) (abs_nonneg _)

private lemma moment_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (moment k) (moment (k + 1) t) t := by
  have ht' : 0 < t / 2 := by positivity
  apply hasDerivAt_tsum_of_isPreconnected (t := Ioi (t / 2)) (y₀ := t)
    (u := fun n => ‖momentTerm (k + 1) n (t / 2)‖)
    (moment_norm_summable (k + 1) ht') isOpen_Ioi (convex_Ioi _).isPreconnected
  · intro n u _
    have h := (((hasDerivAt_id u).const_mul (rate n)).exp).const_mul (rate n ^ k)
    change HasDerivAt (fun x => rate n ^ k * Real.exp (rate n * x)) _ u
    have hd : momentTerm (k + 1) n u =
        rate n ^ k * (Real.exp (rate n * u) * (rate n * 1)) := by
      unfold momentTerm
      rw [pow_succ]
      ring
    rw [hd]
    exact h
  · exact fun n u hu => moment_norm_mono (k + 1) n (le_of_lt hu)
  · show t / 2 < t
    linarith
  · exact moment_summable k ht
  · show t / 2 < t
    linarith

private lemma moment_zero_eq {t : ℝ} (ht : 0 < t) :
    moment 0 t = HurwitzZeta.cosKernel 0 t := by
  have h := (HurwitzZeta.hasSum_int_cosKernel 0 ht).tsum_eq
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h
  unfold moment
  rw [← Complex.ofReal_inj, Complex.ofReal_tsum]
  convert h using 2 <;> simp [momentTerm, rate, mul_assoc]

private lemma moment_zero_inv {t : ℝ} (ht : 0 < t) :
    moment 0 t = t ^ (-(1/2) : ℝ) * moment 0 t⁻¹ := by
  rw [moment_zero_eq ht, moment_zero_eq (inv_pos.mpr ht),
    ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero,
    HurwitzZeta.evenKernel_functional_equation, Real.rpow_neg ht.le,
    HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
  simp [one_div]

private lemma rpow_neg_half_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x ^ (-(1/2) : ℝ)) (-(t ^ (-(1/2) : ℝ)) / (2 * t)) t := by
  convert (Real.hasDerivAt_rpow_const (x := t) (p := -(1/2)) (Or.inl ht.ne')) using 1
  rw [show -(1/2 : ℝ) - 1 = -(1/2) + (-1) by ring, Real.rpow_add ht,
    Real.rpow_neg_one]
  field_simp

private lemma moment_one_inv {t : ℝ} (ht : 0 < t) :
    moment 1 t = -(t ^ (-(1/2) : ℝ)) / (2 * t) * moment 0 t⁻¹ -
      (t ^ (-(1/2) : ℝ)) / t ^ 2 * moment 1 t⁻¹ := by
  have h₀ := moment_deriv 0 ht
  have h₁ := (moment_deriv 0 (inv_pos.mpr ht)).comp t (hasDerivAt_inv ht.ne')
  have h₂ := (rpow_neg_half_deriv ht).mul h₁
  rw [h₀.unique (h₂.congr_of_eventuallyEq ?_)]
  · dsimp [Function.comp_def]
    ring
  · filter_upwards [lt_mem_nhds ht] with x hx using (moment_zero_inv hx)

private lemma moment_two_inv {t : ℝ} (ht : 0 < t) :
    moment 2 t = t ^ (-(1/2) : ℝ) *
      (3 * moment 0 t⁻¹ / (4 * t ^ 2) + 3 * moment 1 t⁻¹ / t ^ 3 + moment 2 t⁻¹ / t ^ 4) := by
  have h₀ := moment_deriv 1 ht
  have h₁ := (moment_deriv 0 (inv_pos.mpr ht)).comp t (hasDerivAt_inv ht.ne')
  have h₂ := (moment_deriv 1 (inv_pos.mpr ht)).comp t (hasDerivAt_inv ht.ne')
  have hA := rpow_neg_half_deriv ht
  have hT := hasDerivAt_id t
  have h := (((hA.neg.div (hT.const_mul 2) (mul_ne_zero (by norm_num) ht.ne')).mul h₁).sub
    ((hA.div (hT.pow 2) (pow_ne_zero _ ht.ne')).mul h₂))
  rw [h₀.unique (h.congr_of_eventuallyEq ?_)]
  · dsimp [Function.comp_def]
    field_simp
    ring
  · filter_upwards [lt_mem_nhds ht] with x hx using (moment_one_inv hx)

/-- The transformation of the fourth harmonic moment follows by differentiating
the Jacobi transformation twice. -/
private def kernel (t : ℝ) : ℝ :=
  (moment 2 t * moment 0 t - 3 * moment 1 t ^ 2) / (2 * π ^ 2)

private lemma kernel_inv {t : ℝ} (ht : 0 < t) :
    kernel t⁻¹ = t ^ 5 * kernel t := by
  have ha : (t ^ (-(1/2) : ℝ)) ^ 2 = t⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num [Real.rpow_neg_one]
  have ha' : t * (t ^ (-(1/2) : ℝ)) ^ 2 = 1 := by rw [ha, mul_inv_cancel₀ ht.ne']
  have hp : π ≠ 0 := Real.pi_pos.ne'
  unfold kernel
  conv_rhs => rw [moment_two_inv ht, moment_zero_inv ht, moment_one_inv ht]
  field_simp
  -- The terms containing the zeroth and first moments cancel.
  simp only [one_div] at *
  linear_combination
    -16 * (moment 2 t⁻¹ * moment 0 t⁻¹ - 3 * moment 1 t⁻¹ ^ 2) * ha'

private lemma moment_bigO (k : ℕ) (hk : k ≠ 0) :
    moment k =O[atTop] (fun t : ℝ => Real.exp (-π * t)) := by
  let C := ∑' n : ℤ, ‖momentTerm k n 1‖
  refine IsBigO.of_bound (C * Real.exp π) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht' : 0 < t := by linarith
  calc
    ‖moment k t‖ ≤ ∑' n : ℤ, ‖momentTerm k n t‖ :=
      norm_tsum_le_tsum_norm (moment_norm_summable k ht')
    _ ≤ ∑' n : ℤ, ‖momentTerm k n 1‖ * Real.exp (-π * (t - 1)) := by
      apply (moment_norm_summable k ht').tsum_le_tsum _
        ((moment_norm_summable k zero_lt_one).mul_right _)
      intro n
      by_cases hn : n = 0
      · simp [hn, momentTerm, rate, zero_pow hk]
      rw [momentTerm, momentTerm, norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _),
        Real.norm_eq_abs (Real.exp _), Real.abs_exp, Real.abs_exp, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)
      have hn' : 1 ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (show 1 ≤ n ^ 2 by
          have := sq_pos_of_ne_zero hn
          omega)
      have h := mul_nonpos_of_nonpos_of_nonneg
        (show rate n + π ≤ 0 by unfold rate; nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hn')])
        (sub_nonneg.mpr ht)
      linarith
    _ = C * Real.exp π * ‖Real.exp (-π * t)‖ := by
      rw [tsum_mul_right, Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add]
      congr 2
      ring

private lemma moment_zero_bigO : moment 0 =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  refine IsBigO.of_bound (∑' n : ℤ, ‖momentTerm 0 n 1‖) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [norm_one, mul_one]
  exact (norm_tsum_le_tsum_norm (moment_norm_summable 0 (by linarith))).trans
    ((moment_norm_summable 0 (by linarith)).tsum_le_tsum
      (fun n => moment_norm_mono 0 n ht) (moment_norm_summable 0 zero_lt_one))

private lemma kernel_bigO (r : ℝ) : kernel =O[atTop] (· ^ r) := by
  have hm (k : ℕ) (hk : k ≠ 0) (p : ℝ) : moment k =O[atTop] (· ^ p) :=
    (moment_bigO k hk).trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos p).isBigO
  have h₁ : (fun t => moment 2 t * moment 0 t) =O[atTop] (· ^ r) := by
    simpa using (hm 2 (by decide) r).mul moment_zero_bigO
  have h₂ : (fun t => moment 1 t ^ 2) =O[atTop] (· ^ r) := by
    refine ((hm 1 (by decide) (r / 2)).mul (hm 1 (by decide) (r / 2))).congr'
      (Eventually.of_forall fun _ => (pow_two _).symm) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht, show r / 2 + r / 2 = r by ring]
  refine ((h₁.sub (h₂.const_mul_left 3)).const_mul_left (2 * π ^ 2)⁻¹).congr
    (fun t => (div_eq_inv_mul _ _).symm) (fun _ => rfl)

private lemma kernel_continuous : ContinuousOn kernel (Ioi 0) := by
  have h (k : ℕ) : ContinuousOn (moment k) (Ioi 0) :=
    fun t ht => (moment_deriv k ht).continuousAt.continuousWithinAt
  exact ((h 2).mul (h 0) |>.sub ((h 1).pow 2 |>.const_mul 3)).div_const _

private def pair (f : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hcont : ContinuousOn f (Ioi 0))
    (hf : ∀ t > 0, f t⁻¹ = t ^ k * f t)
    (hO : ∀ r : ℝ, f =O[atTop] (· ^ r)) : WeakFEPair ℂ where
  f t := f t
  g t := f t
  k := k
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hk := hk
  hε := one_ne_zero
  h_feq t ht := by
    simp [one_div, hf t ht, smul_eq_mul, ofReal_mul]
  hf_top r := by simpa using isBigO_ofReal_left.mpr (hO r)
  hg_top r := by simpa using isBigO_ofReal_left.mpr (hO r)

private def thetaPair : WeakFEPair ℂ :=
  pair kernel 5 (by norm_num) kernel_continuous
    (by intro t ht; simpa only [Real.rpow_ofNat] using kernel_inv ht) kernel_bigO

private lemma thetaPair_strong : IsStrongFEPair thetaPair := ⟨rfl, rfl⟩

private def completedHecke (s : ℂ) : ℂ := mellin (fun t => (kernel t : ℂ)) (s + 2)

private lemma completedHecke_entire : Differentiable ℂ completedHecke := by
  have h := thetaPair_strong.differentiable_Λ
  rw [thetaPair_strong.Λ_eq] at h
  exact h.comp (differentiable_id.add_const 2)

private lemma completedHecke_reflect (s : ℂ) :
    completedHecke (1 - s) = completedHecke s := by
  have h := thetaPair.functional_equation (s + 2)
  rw [thetaPair_strong.Λ_eq, thetaPair_strong.symm_Λ_eq] at h
  change mellin _ ((5 : ℝ) - (s + 2)) = (1 : ℂ) • mellin _ (s + 2) at h
  rw [one_smul, ofReal_ofNat, show (5 : ℂ) - (s + 2) = 1 - s + 2 by ring] at h
  exact h

private lemma mellin_conj_real (f : ℝ → ℝ) (s : ℂ) :
    conj (mellin (fun t => (f t : ℂ)) (conj s)) = mellin (fun t => (f t : ℂ)) s := by
  unfold mellin
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have h := conj_cpow (t : ℂ) (s - 1) (by
    rw [arg_ofReal_of_nonneg ht'.le]
    exact Real.pi_pos.ne)
  simp only [map_sub, map_one, conj_ofReal] at h
  simp only [smul_eq_mul, map_mul, conj_ofReal, ← h]

private lemma completedHecke_conj (s : ℂ) :
    conj (completedHecke (conj s)) = completedHecke s := by
  unfold completedHecke
  simpa only [map_add, map_ofNat] using mellin_conj_real kernel (s + 2)

private abbrev Lattice := ℤ × ℤ
private def qInt (z : Lattice) : ℤ := z.1 ^ 2 + z.2 ^ 2
private def q (z : Lattice) : ℕ := (qInt z).toNat
private def poly (z : Lattice) : ℝ :=
  ((z.1 : ℝ) ^ 4 - 6 * (z.1 : ℝ) ^ 2 * (z.2 : ℝ) ^ 2 + (z.2 : ℝ) ^ 4) / 4

private lemma q_cast (z : Lattice) : (q z : ℤ) = qInt z :=
  Int.toNat_of_nonneg (by unfold qInt; positivity)

private lemma q_real (z : Lattice) : (q z : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
  exact_mod_cast q_cast z

private lemma q_eq_zero (z : Lattice) : q z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    have hr := q_real z
    rw [h, Nat.cast_zero] at hr
    have ha : (z.1 : ℝ) = 0 := by nlinarith [sq_nonneg (z.2 : ℝ)]
    have hb : (z.2 : ℝ) = 0 := by nlinarith [sq_nonneg (z.1 : ℝ)]
    exact Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hb)
  · rintro rfl
    decide

private def shell (n : ℕ) : Finset Lattice :=
  let coords := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (coords ×ˢ coords).filter (fun z => qInt z = (n : ℤ))

private lemma mem_shell {n : ℕ} {z : Lattice} : z ∈ shell n ↔ q z = n := by
  have hn : qInt z = (n : ℤ) ↔ q z = n := by rw [← q_cast]; exact_mod_cast Iff.rfl
  simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hn]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  have he := q_cast z
  rw [hz] at he
  unfold qInt at he
  have bounds (m : ℤ) : -(m ^ 2) ≤ m ∧ m ≤ m ^ 2 := by
    have h (k : ℤ) : k ≤ k ^ 2 := by
      by_cases hk : k ≤ 0
      · exact hk.trans (sq_nonneg _)
      · nlinarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k-1 by omega)]
    exact ⟨by linarith [h (-m)], h m⟩
  obtain ⟨ha, ha'⟩ := bounds z.1
  obtain ⟨hb, hb'⟩ := bounds z.2
  exact ⟨⟨by linarith [sq_nonneg z.2], by linarith [sq_nonneg z.2]⟩,
    ⟨by linarith [sq_nonneg z.1], by linarith [sq_nonneg z.1]⟩⟩

private lemma poly_re (z : Lattice) :
    (((z.1 : ℂ) + (z.2 : ℂ) * I) ^ 4).re = 4 * poly z := by
  unfold poly
  simp only [pow_succ, pow_zero, one_mul, add_re, add_im, mul_re, mul_im, intCast_re,
    intCast_im, I_re, I_im]
  ring

private lemma poly_im_swap (z : Lattice) :
    (((z.2 : ℂ) + (z.1 : ℂ) * I) ^ 4).im = -(((z.1 : ℂ) + (z.2 : ℂ) * I) ^ 4).im := by
  simp only [pow_succ, pow_zero, one_mul, add_re, add_im, mul_re, mul_im, intCast_re,
    intCast_im, I_re, I_im]
  ring

private lemma poly_bound (z : Lattice) : ‖poly z‖ ≤ (q z : ℝ) ^ 2 / 4 := by
  have hm := abs_re_le_norm (((z.1 : ℂ) + (z.2 : ℂ) * I) ^ 4)
  have hn : ‖(z.1 : ℂ) + (z.2 : ℂ) * I‖ ^ 2 = (q z : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, q_real]
    simp
    ring
  rw [poly_re, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), norm_pow,
    show (4 : ℕ) = 2 * 2 by decide, pow_mul, hn] at hm
  rw [Real.norm_eq_abs]
  linarith

-- Exchanging the two coordinates cancels the imaginary part on each shell.
private lemma shell_sum (n : ℕ) :
    (∑ z ∈ shell n, ((z.1 : ℂ) + (z.2 : ℂ) * I) ^ 4) =
      ((4 * ∑ z ∈ shell n, poly z : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [ofReal_re, Finset.mul_sum]
    change reCLM (∑ z ∈ shell n, _) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun z _ => poly_re z
  · have hswap : (∑ z ∈ shell n, (((z.2 : ℂ) + (z.1 : ℂ) * I) ^ 4).im) =
        ∑ z ∈ shell n, (((z.1 : ℂ) + (z.2 : ℂ) * I) ^ 4).im := by
      refine Finset.sum_bij (fun z _ => z.swap) ?_ ?_ ?_ ?_
      · intro z hz
        simpa [mem_shell, q, qInt, add_comm] using hz
      · intro a _ b _ hab
        exact Prod.swap_injective hab
      · intro a ha
        refine ⟨a.swap, ?_, by simp⟩
        simpa [mem_shell, q, qInt, add_comm] using ha
      · intros
        rfl
    simp_rw [poly_im_swap, Finset.sum_neg_distrib] at hswap
    rw [ofReal_im]
    change imCLM (∑ z ∈ shell n, _) = 0
    rw [map_sum]
    change (∑ z ∈ shell n, (((z.1 : ℂ) + (z.2 : ℂ) * I) ^ 4).im) = 0
    linarith

private lemma gaussianCoeff_eq (n : ℕ) :
    gaussianCoeff n = (∑ z ∈ shell n, (poly z : ℂ)) / (n : ℂ) ^ 2 := by
  change (∑ z ∈ shell n, _) / (4 * (n : ℂ) ^ 2) = _
  rw [shell_sum, ofReal_mul, ofReal_ofNat, ofReal_sum]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn]

private lemma lattice_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun z : Lattice => ‖poly z‖ / (q z : ℝ) ^ (σ+2)) := by
  let e := (finTwoArrowEquiv ℤ).symm
  have h := (e.summable_iff.mpr (EisensteinSeries.summable_one_div_norm_rpow
    (by linarith : 2 < 2 * σ))).mul_left (1 / 4)
  refine h.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
  by_cases hz : q z = 0
  · rw [(q_eq_zero z).mp hz]
    simp [poly]
    positivity
  have hq : (0 : ℝ) < q z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hn : 0 < ‖e z‖ := by
    apply norm_pos_iff.mpr
    intro he
    apply hz
    suffices z = (0, 0) from (q_eq_zero z).mpr this
    apply e.injective
    simpa [e, finTwoArrowEquiv_symm_apply] using he
  have hb : ‖e z‖ ^ 2 ≤ (q z : ℝ) := by
    rw [q_real, EisensteinSeries.norm_eq_max_natAbs, Nat.cast_max]
    simp only [e, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_natAbs, Int.cast_abs]
    rcases le_total |(z.1 : ℝ)| |(z.2 : ℝ)| with h | h
    · rw [max_eq_right h, sq_abs]
      linarith [sq_nonneg (z.1 : ℝ)]
    · rw [max_eq_left h, sq_abs]
      linarith [sq_nonneg (z.2 : ℝ)]
  calc
    ‖poly z‖ / (q z : ℝ) ^ (σ+2) ≤ ((q z : ℝ) ^ 2 / 4) / (q z : ℝ) ^ (σ+2) :=
      div_le_div_of_nonneg_right (poly_bound z) (by positivity)
    _ = (1 / 4) * (q z : ℝ) ^ (-σ) := by
      rw [Real.rpow_add hq, Real.rpow_neg hq.le, Real.rpow_two]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      change _ ≤ ‖e z‖ ^ (-(2 * σ))
      rw [show -(2 * σ) = (2 : ℝ) * -σ by ring, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hn) hb (by linarith)

private lemma tsum_shell (f : Lattice → ℂ) (hf : Summable f) :
    HasSum (fun n : ℕ => ∑ z ∈ shell n, f z) (∑' z, f z) := by
  refine (hf.hasSum.tsum_fiberwise q).congr_fun fun n => ?_
  have h : q ⁻¹' ({n} : Set ℕ) = (shell n : Set Lattice) := by
    ext z
    simp [mem_shell]
  change (∑ z ∈ shell n, f z) = ∑' z : (q ⁻¹' ({n} : Set ℕ)), f z
  rw [h]
  exact (Finset.tsum_subtype (shell n) f).symm

private lemma dirichlet_lattice_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : Lattice => (poly z : ℂ) / (q z : ℂ) ^ (s + 2)) := by
  apply (lattice_summable hs).of_norm_bounded
  intro z
  by_cases hz : q z = 0
  · have hpoly : poly z = 0 := by rw [(q_eq_zero z).mp hz]; norm_num [poly]
    simp [hpoly]
  rw [norm_div, norm_real, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))]
  simp

private lemma shell_dirichlet (s : ℂ) (n : ℕ) :
    (∑ z ∈ shell n, (poly z : ℂ) / (q z : ℂ) ^ (s + 2)) = LSeries.term gaussianCoeff s n := by
  trans (∑ z ∈ shell n, (poly z : ℂ) / (n : ℂ) ^ (s + 2))
  · exact Finset.sum_congr rfl fun z hz => by rw [mem_shell.mp hz]
  rw [← Finset.sum_div]
  rcases eq_or_ne n 0 with rfl | hn
  · have h : shell 0 = {(0, 0)} := by ext z; simp [mem_shell, q_eq_zero]
    simp [h, poly, LSeries.term]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, gaussianCoeff_eq, div_div, cpow_add _ _ hn', cpow_two, mul_comm]

private lemma hecke_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum gaussianCoeff s (∑' z : Lattice, (poly z : ℂ) / (q z : ℂ) ^ (s + 2)) := by
  exact (tsum_shell _ (dirichlet_lattice_summable hs)).congr_fun (fun n => (shell_dirichlet s n).symm)

private lemma LSeries_eq_shift (f : ℕ → ℂ) {s : ℂ} (hf : LSeriesSummable f s) :
    LSeries f s = ∑' n : ℕ, f (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s := by
  unfold LSeries
  rw [hf.tsum_eq_zero_add]
  simp only [LSeries.term_zero, zero_add, LSeries.term_of_ne_zero (Nat.succ_ne_zero _)]

private lemma hecke_eq_lattice {s : ℂ} (hs : 1 < s.re) :
    heckeSeries s = ∑' z : Lattice, (poly z : ℂ) / (q z : ℂ) ^ (s + 2) := by
  rw [← (hecke_hasSum hs).LSeries_eq, LSeries_eq_shift _ (hecke_hasSum hs).LSeriesSummable]
  rfl

private def pSeries (n : ℤ) : ℝ := ((n : ℝ) ^ 2)⁻¹

private lemma pSeries_sum : HasSum pSeries (π ^ 2 / 3) := by
  have hn : HasSum (fun n : ℕ => pSeries n) (π ^ 2 / 6) := by
    simpa [pSeries, one_div] using hasSum_zeta_two
  have hnn : HasSum (fun n : ℕ => pSeries (-(n : ℤ))) (π ^ 2 / 6) := by
    simpa [pSeries] using hn
  have hh : Summable pSeries := .of_nat_of_neg hn.summable hnn.summable
  have hval : (∑' n, pSeries n) = π ^ 2 / 3 := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun x => by simp [pSeries]) hh]
    have hp : (∑' n : ℕ+, pSeries n) = π ^ 2 / 6 := by
      rw [tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ => pSeries n) (by norm_num [pSeries])]
      exact hn.tsum_eq
    rw [hp]
    simp [pSeries]
    ring
  rw [← hval]
  exact hh.hasSum

-- The four unit-axis points contribute one, and the total off-axis bound is below one.
private lemma hecke_two_ne_zero : heckeSeries 2 ≠ 0 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  rw [hecke_eq_lattice hs]
  simp only [show (2 : ℂ) + 2 = 4 by norm_num, cpow_ofNat]
  let f (z : Lattice) : ℝ := poly z / (q z : ℝ) ^ 4
  let g (z : Lattice) : ℝ := pSeries z.1 * pSeries z.2 / 16
  have hf : Summable f := by
    apply (lattice_summable (σ := 2) (by norm_num)).of_norm_bounded
    intro z
    norm_num [f, norm_div]
  have hgprod := pSeries_sum.summable.mul_of_nonneg pSeries_sum.summable
    (show 0 ≤ pSeries from fun _ => by unfold pSeries; positivity)
    (show 0 ≤ pSeries from fun _ => by unfold pSeries; positivity)
  have hg : Summable g := hgprod.div_const 16
  have hgval : (∑' z, g z) = (π ^ 2 / 3) ^ 2 / 16 := by
    simp only [g, tsum_div_const]
    rw [pow_two]
    exact congrArg (· / 16) (pSeries_sum.mul pSeries_sum hgprod).tsum_eq
  have hb (z : Lattice) : 0 ≤ f z + g z := by
    obtain ⟨x, y⟩ := z
    by_cases hx : x = 0
    · subst x
      simp [f, g, poly, pSeries]
      positivity
    by_cases hy : y = 0
    · subst y
      simp [f, g, poly, pSeries]
      positivity
    have hx' : 0 < (x : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hx)
    have hy' : 0 < (y : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hy)
    have hq : (0 : ℝ) < q (x, y) := by rw [q_real]; exact add_pos hx' hy'
    have h₁ : -(q (x, y) : ℝ) ^ 2 / 4 ≤ poly (x, y) := by
      have hh := neg_le_of_abs_le (poly_bound (x, y))
      simpa [Real.norm_eq_abs, neg_div] using hh
    have h₂ : (1 / (4 * (q (x, y) : ℝ) ^ 2)) ≤ g (x, y) := by
      have he : g (x, y) = 1 / (16 * ((x : ℝ) ^ 2 * (y : ℝ) ^ 2)) := by
        dsimp [g, pSeries]
        field_simp
      rw [he]
      apply one_div_le_one_div_of_le (by positivity)
      rw [q_real]
      nlinarith [sq_nonneg ((x : ℝ) ^ 2 - (y : ℝ) ^ 2)]
    have h₃ : -(1 / (4 * (q (x, y) : ℝ) ^ 2)) ≤ f (x, y) := by
      refine le_trans ?_ (div_le_div_of_nonneg_right h₁ (by positivity))
      apply le_of_eq
      field_simp
    linarith
  let axes : Finset Lattice := {(1, 0), (-1, 0), (0, 1), (0, -1)}
  have haxes : (∑ z ∈ axes, (f z + g z)) = 1 := by
    have hq₁ : q (1, 0) = 1 := by decide
    have hq₂ : q (-1, 0) = 1 := by decide
    have hq₃ : q (0, 1) = 1 := by decide
    have hq₄ : q (0, -1) = 1 := by decide
    norm_num [axes, f, g, poly, pSeries, hq₁, hq₂, hq₃, hq₄]
  have hsum := (hf.add hg).sum_le_tsum axes (fun z _ => hb z)
  rw [haxes, (hf.tsum_add hg), hgval] at hsum
  have hglt : (π ^ 2 / 3) ^ 2 / 16 < 1 := by
    have hp := Real.pi_lt_d2
    have hp' := Real.pi_pos
    have h : π ^ 2 / 3 < 4 := by nlinarith
    nlinarith [sq_nonneg π]
  rw [show (fun z : Lattice => (poly z : ℂ) / (q z : ℂ) ^ 4) = (fun z => (f z : ℂ)) by
    funext z; simp [f]]
  rw [← ofReal_tsum, ofReal_ne_zero]
  linarith

private lemma moment_prod_hasSum (k l : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun z : Lattice => momentTerm k z.1 t * momentTerm l z.2 t)
      (moment k t * moment l t) := by
  apply (moment_summable k ht).hasSum.mul (moment_summable l ht).hasSum
  apply Summable.of_norm
  simp_rw [norm_mul]
  exact (moment_norm_summable k ht).mul_of_nonneg (moment_norm_summable l ht)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

-- The product of the one-dimensional moments gives the harmonic lattice sum.
private lemma kernel_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun z : Lattice => (poly z : ℂ) * Real.exp (-π * (q z : ℝ) * t))
      (kernel t : ℂ) := by
  have h := ((moment_prod_hasSum 2 0 ht).add (moment_prod_hasSum 0 2 ht)).sub
    ((moment_prod_hasSum 1 1 ht).mul_left 6)
  have he : (moment 2 t * moment 0 t + moment 0 t * moment 2 t -
      6 * (moment 1 t * moment 1 t)) / (4 * π ^ 2) = kernel t := by
    unfold kernel
    field_simp [Real.pi_pos.ne']
    ring
  simp_rw [← ofReal_mul]
  rw [hasSum_ofReal, ← he]
  refine (h.div_const (4 * π ^ 2)).congr_fun fun z => ?_
  have hm (k l : ℕ) : momentTerm k z.1 t * momentTerm l z.2 t =
      rate z.1 ^ k * rate z.2 ^ l * Real.exp (-π * (q z : ℝ) * t) := by
    unfold momentTerm
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    rw [q_real, rate, rate]
    ring
  simp only [hm, poly, rate, pow_zero, one_mul, mul_one, pow_one]
  field_simp [Real.pi_pos.ne']
  ring

private lemma completedHecke_eq {s : ℂ} (hs : 1 < s.re) :
    completedHecke s =
      (π : ℂ) ^ (-(s + 2)) * Gamma (s + 2) * heckeSeries s := by
  have hs' : 0 < (s + 2).re := by simp; linarith
  have h := hasSum_mellin_pi_mul (q := fun z : Lattice => (q z : ℝ))
    (fun z => by
      by_cases hz : q z = 0
      · left
        rw [(q_eq_zero z).mp hz]
        norm_num [poly]
      · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)))
    hs' (fun t ht => kernel_hasSum ht) (by
      simpa only [add_re, show (2 : ℂ).re = 2 by norm_num, norm_real] using lattice_summable hs)
  rw [completedHecke, hecke_eq_lattice hs, ← h.tsum_eq]
  simp only [ofReal_natCast, ← tsum_mul_left, mul_div_assoc]

private lemma zeta_conj (s : ℂ) :
    conj (completedRiemannZeta (conj s)) = completedRiemannZeta s := by
  let G := (HurwitzZeta.hurwitzEvenFEPair 0).f_modif
  have hreal : (fun t => ((G t).re : ℂ)) = G := by
    funext t
    rw [← Complex.conj_eq_iff_re]
    change conj ((HurwitzZeta.hurwitzEvenFEPair 0).f_modif t) = _
    by_cases h₁ : t ∈ Ioi (1 : ℝ) <;> by_cases h₂ : t ∈ Ioo (0 : ℝ) 1 <;>
      simp [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, G, h₁, h₂, smul_eq_mul]
  have h := mellin_conj_real (fun t => (G t).re) (s / 2)
  rw [hreal] at h
  simp only [completedRiemannZeta_eq, completedRiemannZeta₀,
    HurwitzZeta.completedHurwitzZetaEven₀, WeakFEPair.Λ₀, map_sub, map_div₀,
    map_one, map_ofNat, conj_conj]
  change conj (mellin G (conj s / 2)) / 2 - 1 / s - 1 / (1 - s) =
    mellin G (s / 2) / 2 - 1 / s - 1 / (1 - s)
  have h' : conj (mellin G (conj s / 2)) = mellin G (s / 2) := by
    simpa only [map_div₀, map_ofNat] using h
  rw [h']

private lemma zeta_meromorphic : Meromorphic completedRiemannZeta := by
  have h₀ : Meromorphic completedRiemannZeta₀ :=
    fun s => (differentiable_completedZeta₀.analyticAt s).meromorphicAt
  rw [show completedRiemannZeta = (fun s => completedRiemannZeta₀ s - 1 / s - 1 / (1 - s))
    from funext completedRiemannZeta_eq]
  have hid : Meromorphic (fun s : ℂ => s) := fun s => MeromorphicAt.id s
  have h₁ : Meromorphic (fun _ : ℂ => (1 : ℂ)) := Meromorphic.const 1
  exact (h₀.fun_sub (h₁.fun_div hid)).fun_sub (h₁.fun_div (h₁.fun_sub hid))

private lemma zeta_term_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun _ => 1) s := by
  exact LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (by simp) hs

private lemma zeta_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun _ => 1) s = ∑' n : ℕ, 1 / (n : ℂ) ^ s := by
  rw [LSeries_eq_shift _ (zeta_term_summable hs), ← zeta_eq_tsum_one_div_nat_cpow hs,
    zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  simp [Nat.cast_add]

private def convCoeff : ℕ → ℂ := LSeries.convolution (fun _ => 1) gaussianCoeff

private lemma convCoeff_eq (n : ℕ) : convCoeff n = ∑ d ∈ n.divisors, gaussianCoeff d := by
  rw [convCoeff, LSeries.convolution_def]
  change (∑ p ∈ n.divisorsAntidiagonal, 1 * gaussianCoeff p.2) = _
  rw [← Nat.map_div_left_divisors, Finset.sum_map]
  simp only [one_mul]
  rfl

private lemma product_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖productTerm s n‖) := by
  have h := (zeta_term_summable hs).convolution (hecke_hasSum hs).LSeriesSummable
  change Summable (LSeries.term convCoeff s) at h
  have hn := summable_norm_iff.mpr h
  have hshift := (summable_nat_add_iff (f := fun n => ‖LSeries.term convCoeff s n‖) 1).2 hn
  simpa only [LSeries.term_of_ne_zero (Nat.succ_ne_zero _), convCoeff_eq, productTerm] using hshift

private lemma product_eq {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, 1 / (n : ℂ) ^ s) * heckeSeries s = ∑' n : ℕ, productTerm s n := by
  unfold heckeSeries
  rw [← zeta_LSeries hs, ← LSeries_eq_shift _ (hecke_hasSum hs).LSeriesSummable]
  change LSeries (fun _ => 1) s * LSeries gaussianCoeff s = _
  rw [← LSeries_convolution' (zeta_term_summable hs) (hecke_hasSum hs).LSeriesSummable]
  exact (LSeries_eq_shift convCoeff ((zeta_term_summable hs).convolution
    (hecke_hasSum hs).LSeriesSummable)).trans (tsum_congr fun n => by
      rw [convCoeff_eq, productTerm])

private lemma gamma_scale (s : ℂ) :
    (π : ℂ) ^ 2 * ((π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s + 2))) =
      ((Real.rpow π (-(3 : ℝ) / 2) : ℝ) : ℂ) ^ s := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [← cpow_two, ← cpow_add _ _ hπ, ← cpow_add _ _ hπ,
    show (2 : ℂ) + (-s / 2 + -(s + 2)) = (-(3 : ℂ) / 2) * s by ring]
  rw [cpow_mul s]
  · change ((π : ℂ) ^ (-(3 : ℂ) / 2)) ^ s = ((π ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) ^ s
    simpa only [ofReal_div, ofReal_neg, ofReal_ofNat] using
      congrArg (fun w : ℂ => w ^ s) (ofReal_cpow Real.pi_pos.le (-(3 : ℝ) / 2)).symm
  · rw [← ofReal_log Real.pi_pos.le]
    simp [mul_im, div_ofNat_im, neg_im, Real.pi_pos]
  · rw [← ofReal_log Real.pi_pos.le]
    simp [mul_im, div_ofNat_im, neg_im, Real.pi_pos.le]

private def quotient (s : ℂ) : ℂ :=
  2 * (π : ℂ) ^ 2 * completedRiemannZeta s * completedHecke s / ((s - 2)*(s + 1))

-- Two gamma recurrences cancel the quadratic denominator.
private lemma quotient_eq {s : ℂ} (hs : 1 < s.re) (h₂ : s ≠ 2) :
    quotient s = gammaFactor s * ∑' n : ℕ, productTerm s n := by
  have h₁ : s + 1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hhalf : s / 2 - 1 ≠ 0 := by
    intro he
    apply h₂
    linear_combination 2 * he
  have g₁ := Gamma_add_one (s / 2 - 1) hhalf
  rw [sub_add_cancel] at g₁
  have g₂ := Gamma_add_one (s + 1) h₁
  rw [show s + 1 + 1 = s + 2 by ring] at g₂
  rw [quotient, completedZeta_eq_tsum_of_one_lt_re hs, completedHecke_eq hs,
    ← product_eq hs, gammaFactor, ← gamma_scale, g₁, g₂]
  field_simp [sub_ne_zero.mpr h₂, h₁]

private lemma completedHecke_two_ne_zero : completedHecke 2 ≠ 0 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  rw [completedHecke_eq hs]
  exact mul_ne_zero (mul_ne_zero
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_pos.ne')))
    (Gamma_ne_zero_of_re_pos (by norm_num))) hecke_two_ne_zero

private lemma quotient_meromorphic : Meromorphic quotient := by
  have hM : Meromorphic completedHecke := fun s => (completedHecke_entire.analyticAt s).meromorphicAt
  unfold quotient
  have hz := zeta_meromorphic
  have hid : Meromorphic (fun s : ℂ => s) := fun s => MeromorphicAt.id s
  have h₁ := Meromorphic.const (𝕜 := ℂ) (1 : ℂ)
  have h₂ := Meromorphic.const (𝕜 := ℂ) (2 : ℂ)
  exact (((Meromorphic.const (2 * (π : ℂ) ^ 2)).fun_mul hz).fun_mul hM).fun_div
    ((hid.fun_sub h₂).fun_mul (hid.fun_add h₁))

private lemma quotient_reflect (s : ℂ) : quotient s = star (quotient (star (1 - s))) := by
  change quotient s = conj (quotient (conj (1 - s)))
  unfold quotient
  simp only [map_div₀, map_mul, map_pow, map_ofNat, conj_ofReal, zeta_conj, completedHecke_conj,
    map_sub, map_add, map_one, conj_conj, completedRiemannZeta_one_sub, completedHecke_reflect]
  congr 1
  ring

private lemma quotient_residue :
    ∃ r : ℂ, r ≠ 0 ∧ Tendsto (fun s : ℂ => (s - 2) * quotient s) (𝓝[≠] (2 : ℂ)) (𝓝 r) := by
  have hz2 : completedRiemannZeta 2 ≠ 0 := by
    have hs : 1 < (2 : ℂ).re := by norm_num
    rw [completedZeta_eq_tsum_of_one_lt_re hs, ← zeta_eq_tsum_one_div_nat_cpow hs, riemannZeta_two]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hπ))
      (Gamma_ne_zero_of_re_pos (by norm_num))) (div_ne_zero (pow_ne_zero _ hπ) (by norm_num))
  let numerator := fun s : ℂ => 2 * (π : ℂ) ^ 2 * completedRiemannZeta s * completedHecke s
  have hz := (differentiableAt_completedZeta (by norm_num : (2 : ℂ) ≠ 0)
    (by norm_num : (2 : ℂ) ≠ 1)).continuousAt
  have hn : ContinuousAt numerator 2 :=
    ((continuousAt_const.mul hz).mul (completedHecke_entire 2).continuousAt)
  have hc : ContinuousAt (fun s : ℂ => numerator s / (s + 1)) 2 :=
    hn.div (continuousAt_id.add continuousAt_const) (by norm_num)
  refine ⟨numerator 2 / (2+1), ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_pos.ne'))) hz2) completedHecke_two_ne_zero)
      (by norm_num)
  · refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    have h : ∀ᶠ s : ℂ in 𝓝[≠] (2 : ℂ), s ≠ 2 := self_mem_nhdsWithin
    filter_upwards [h] with s hs
    rw [quotient, ← mul_div_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr hs)]

end OMA.GaussianTheta392513

open OMA.GaussianTheta392513 in
theorem OMA.solution : type_of% @OMA.S_mo_392513.main := by
  exact ⟨completedHecke, completedHecke_entire, completedHecke_two_ne_zero,
    fun _ hs => completedHecke_eq hs, quotient_meromorphic, quotient_reflect,
    fun _ hs => product_summable hs, fun _ hs h₂ => quotient_eq hs h₂, quotient_residue⟩
