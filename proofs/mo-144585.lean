import OMAStatements.S_mo_144585
import Mathlib

/-!
Proof for mo-144585.

Claim: for a standard Brownian motion W (Mathlib IsBrownianReal) and t, the random variable
X ω = W (W t ω ^ 2) ω is integrable and has mean 0.

Route. Discretize the random time tau = (W t)^2: tau_n = min (ceil (tau 2^n)) (n 2^n) / 2^n,
which takes the finitely many dyadic values k / 2^n, k at most n 2^n. Put X_n ω = W (tau_n ω) ω.
* conv: X_n tends to X almost surely (paths are a.s. continuous and tau_n tends to tau).
* meas: each X_n is a.e. strongly measurable (finite sum of indicator of W t times W at a fixed time).
* sym: the integral of each X_n is 0. Each summand f(W t) W d with f even has mean 0 because
  (W t, W d) and (-W t, -W d) have the same law (IsBrownianReal.neg and the finite-dimensional laws).
* ui: the family X_n is uniformly integrable, because sup_n E[X_n ^ 2] is finite. Write
  W d = c_d W t + Z_d with c_d = min d t / t, Z_d = W d - c_d W t independent of W t (jointly
  Gaussian with zero covariance, IsGaussianProcess.indepFun_of_covariance_eq_zero), and
  E[Z_d ^ 2] at most 2 d + 2 t. Then E[X_n ^ 2] = sum_d E[W d ^ 2 1(tau_n = d)] is at most
  2 E[W t ^ 2] + 2 sum_d (2 d + 2 t) P(tau_n = d) = 6 t + 4 E[tau_n], at most 10 t + 4, since
  tau_n is at most W t ^ 2 + 1. An L2-bounded family on a probability space is uniformly integrable.
Then Vitali (UniformIntegrable.integrable_of_ae_tendsto, tendsto_Lp_finite_of_tendsto_ae) gives
integrability of X and E[X] = lim E[X_n] = 0.
-/

namespace OMA.P_mo_144585

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

/-- the grid index of the approximation of the time x ^ 2 at level n -/
noncomputable def gN (n : ℕ) (x : ℝ) : ℕ := min ⌈x ^ 2 * 2 ^ n⌉₊ (n * 2 ^ n)

/-- the dyadic, capped approximation of the random time (W t)^2 -/
noncomputable def tauN (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (gN n (W t ω) : ℝ≥0) / 2 ^ n

/-- one summand of the approximation -/
noncomputable def F (n k : ℕ) (x y : ℝ) : ℝ := if gN n x = k then y else 0

lemma gN_le (n : ℕ) (x : ℝ) : gN n x ≤ n * 2 ^ n := min_le_right _ _

lemma gN_neg (n : ℕ) (x : ℝ) : gN n (-x) = gN n x := by simp [gN]

lemma measurable_gN (n : ℕ) : Measurable (gN n) := by
  have h1 : Measurable (fun x : ℝ => ⌈x ^ 2 * 2 ^ n⌉₊) :=
    Nat.measurable_ceil.comp (by fun_prop)
  exact (measurable_from_nat (f := fun m : ℕ => min m (n * 2 ^ n))).comp h1

lemma measurable_F (n k : ℕ) : Measurable (fun p : ℝ × ℝ => F n k p.1 p.2) := by
  unfold F
  refine Measurable.ite ?_ measurable_snd measurable_const
  exact (measurable_gN n).comp measurable_fst (measurableSet_singleton k)

lemma F_neg (n k : ℕ) (x y : ℝ) : F n k (-x) (-y) = - F n k x y := by
  unfold F; rw [gN_neg]; split_ifs <;> simp

lemma norm_F_le (n k : ℕ) (x y : ℝ) : ‖F n k x y‖ ≤ ‖y‖ := by
  unfold F; split_ifs <;> simp

/-- the approximating random variables -/
noncomputable def XN (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ := W (tauN W t n ω) ω

/-- the target random variable -/
noncomputable def X (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := W ⟨W t ω ^ 2, sq_nonneg _⟩ ω

lemma XN_eq (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    XN W t n ω = ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      F n k (W t ω) (W ((k : ℝ≥0) / 2 ^ n) ω) := by
  unfold XN tauN F
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (gN_le n _)))]

lemma term_meas (hB : IsBrownianReal W P) (t d : ℝ≥0) (n k : ℕ) :
    AEStronglyMeasurable (fun ω => F n k (W t ω) (W d ω)) P :=
  ((measurable_F n k).comp_aemeasurable
    ((hB.aemeasurable t).prodMk (hB.aemeasurable d))).aestronglyMeasurable

lemma term_int (hB : IsBrownianReal W P) (t d : ℝ≥0) (n k : ℕ) :
    Integrable (fun ω => F n k (W t ω) (W d ω)) P :=
  (hB.integrable_eval d).norm.mono' (term_meas hB t d n k)
    (Eventually.of_forall fun ω => norm_F_le n k _ _)

lemma term_zero_aux (hB : IsBrownianReal W P) (t d : ℝ≥0) (G : ℝ → ℝ → ℝ)
    (hGm : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) (hGo : ∀ x y, G (-x) (-y) = - G x y)
    (I : Finset ℝ≥0) (ht : t ∈ I) (hd : d ∈ I) :
    ∫ ω, G (W t ω) (W d ω) ∂P = 0 := by
  have hp : Measurable (fun x : I → ℝ => (x ⟨t, ht⟩, x ⟨d, hd⟩)) := by fun_prop
  have hG : Measurable (fun x : I → ℝ => G (x ⟨t, ht⟩) (x ⟨d, hd⟩)) := hGm.comp hp
  have h1 := (hB.hasLaw I).integral_comp hG.aestronglyMeasurable
  have h2 := (hB.neg.hasLaw I).integral_comp hG.aestronglyMeasurable
  have e1 : (∫ ω, G (W t ω) (W d ω) ∂P) =
      ∫ x, G (x ⟨t, ht⟩) (x ⟨d, hd⟩) ∂(ProbabilityTheory.BrownianReal.projectiveFamily I) := by
    rw [← h1]
    rfl
  have e2 : (∫ ω, - G (W t ω) (W d ω) ∂P) =
      ∫ x, G (x ⟨t, ht⟩) (x ⟨d, hd⟩) ∂(ProbabilityTheory.BrownianReal.projectiveFamily I) := by
    rw [← h2]
    congr 1
    funext ω
    change _ = G (-(W t ω)) (-(W d ω))
    rw [hGo]
  rw [integral_neg] at e2
  linarith

lemma term_zero (hB : IsBrownianReal W P) (t d : ℝ≥0) (n k : ℕ) :
    ∫ ω, F n k (W t ω) (W d ω) ∂P = 0 :=
  term_zero_aux hB t d (F n k) (measurable_F n k) (F_neg n k) {t, d} (by simp) (by simp)

lemma tauN_tendsto (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun n => tauN W t n ω) atTop (𝓝 (⟨W t ω ^ 2, sq_nonneg _⟩ : ℝ≥0)) := by
  apply NNReal.tendsto_coe.mp
  show Tendsto (fun n => (tauN W t n ω : ℝ)) atTop (𝓝 (W t ω ^ 2))
  set x := W t ω
  have hs : (0 : ℝ) ≤ x ^ 2 := sq_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_ge (x ^ 2)
  have key : ∀ n : ℕ, N ≤ n → (tauN W t n ω : ℝ) = (⌈x ^ 2 * 2 ^ n⌉₊ : ℝ) / 2 ^ n := by
    intro n hn
    have hle : ⌈x ^ 2 * 2 ^ n⌉₊ ≤ n * 2 ^ n := by
      rw [Nat.ceil_le]
      push_cast
      have : x ^ 2 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
      nlinarith [pow_pos (two_pos (α := ℝ)) n]
    simp [tauN, gN, min_eq_left hle, x]
  have hpos : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => pow_pos two_pos n
  have lo : ∀ᶠ n in atTop, x ^ 2 ≤ (tauN W t n ω : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [key n hn, le_div_iff₀ (hpos n)]
    exact Nat.le_ceil _
  have hi : ∀ᶠ n in atTop, (tauN W t n ω : ℝ) ≤ x ^ 2 + (1 / 2) ^ n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [key n hn, div_le_iff₀ (hpos n)]
    have h1 := Nat.ceil_lt_add_one (mul_nonneg hs (hpos n).le)
    have h2 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith
  have hlim : Tendsto (fun n : ℕ => x ^ 2 + ((1 : ℝ) / 2) ^ n) atTop (𝓝 (x ^ 2)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2)
      (by norm_num) (by norm_num)).const_add (x ^ 2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim lo hi

lemma conv (hB : IsBrownianReal W P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => XN W t n ω) atTop (𝓝 (X W t ω)) := by
  filter_upwards [hB.cont] with ω hω
  exact (hω.tendsto _).comp (tauN_tendsto t ω)

lemma meas (hB : IsBrownianReal W P) (t : ℝ≥0) (n : ℕ) :
    AEStronglyMeasurable (XN W t n) P := by
  have : XN W t n = fun ω => ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      F n k (W t ω) (W ((k : ℝ≥0) / 2 ^ n) ω) := funext (XN_eq t n)
  rw [this]
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => term_meas hB t _ n k

lemma sym (hB : IsBrownianReal W P) (t : ℝ≥0) (n : ℕ) :
    ∫ ω, XN W t n ω ∂P = 0 := by
  simp_rw [XN_eq t n]
  rw [integral_finsetSum _ fun k _ => term_int hB t _ n k]
  exact Finset.sum_eq_zero fun k _ => term_zero hB t _ n k

/-- An L2-bounded sequence on a probability space is uniformly integrable. -/
lemma ui_of_l2 (f : ℕ → Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) P) (M : ℝ≥0)
    (hM : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P ≤ M) : UniformIntegrable f 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε => ?_
  obtain ⟨e, he⟩ : ∃ e : ℝ≥0, (e : ℝ) = ε := ⟨⟨ε, hε.le⟩, rfl⟩
  have hepos : 0 < e := by rw [← NNReal.coe_pos, he]; exact hε
  refine ⟨M / e + 1, fun n => ?_⟩
  set C : ℝ≥0 := M / e + 1 with hCdef
  have hC : 0 < C := by positivity
  rw [eLpNorm_one_eq_lintegral_enorm]
  have pt : ∀ ω, ‖({x | C ≤ ‖f n x‖₊}.indicator (f n)) ω‖ₑ ≤ ‖f n ω‖ₑ ^ 2 / C := by
    intro ω
    by_cases h : C ≤ ‖f n ω‖₊
    · rw [Set.indicator_of_mem (by exact h)]
      rw [ENNReal.le_div_iff_mul_le (by simp [hC.ne']) (by simp), pow_two]
      gcongr
      rw [enorm_eq_nnnorm]
      exact_mod_cast h
    · rw [Set.indicator_of_notMem (by exact h)]
      simp
  calc ∫⁻ ω, ‖({x | C ≤ ‖f n x‖₊}.indicator (f n)) ω‖ₑ ∂P
      ≤ ∫⁻ ω, ‖f n ω‖ₑ ^ 2 / C ∂P := lintegral_mono pt
    _ = (∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P) / C := by
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (by simp [hC.ne'])]
    _ ≤ (M : ℝ≥0∞) / C := by gcongr; exact hM n
    _ ≤ ENNReal.ofReal ε := by
        rw [ENNReal.div_le_iff (by simp [hC.ne']) (by simp)]
        rw [← he, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul]
        norm_cast
        rw [hCdef, mul_add, mul_one, mul_div_cancel₀ _ hepos.ne']
        exact le_self_add

lemma esq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

lemma of_le (a b c : ℝ) (h : a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2) :
    ENNReal.ofReal (a ^ 2) ≤ 2 * ENNReal.ofReal (b ^ 2) + 2 * ENNReal.ofReal (c ^ 2) := by
  calc ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (2 * b ^ 2 + 2 * c ^ 2) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num)]
      simp

lemma second_moment (hB : IsBrownianReal W P) (d : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (W d ω ^ 2) ∂P = d := by
  have h1 := (hB.hasLaw_eval d).variance_eq
  rw [variance_id_gaussianReal] at h1
  have h2 := (hB.isGaussianProcess.hasGaussianLaw_eval d).memLp_two.ofReal_variance_eq
  rw [h1, evariance, hB.integral_eval] at h2
  simp only [sub_zero, esq] at h2
  rw [← h2]
  simp

/-- W d - c W t is independent of W t when c t = min t d (jointly Gaussian, covariance 0). -/
lemma indep_aux (hB : IsBrownianReal W P) (t d : ℝ≥0) (c : ℝ)
    (hc : c * (t : ℝ) = ((min t d : ℝ≥0) : ℝ)) :
    IndepFun (W t) (fun ω => W d ω - c * W t ω) P := by
  have hG := hB.toIsPreBrownianReal
  have mX := fun s => hG.aemeasurable s
  have key : IndepFun (fun ω (_ : Unit) => W t ω) (fun ω (_ : Unit) => W d ω - c * W t ω) P := by
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun (_ : Unit) => W t)
      (Y := fun (_ : Unit) ω => W d ω - c * W t ω)
    · apply hG.isGaussianProcess.of_isGaussianProcess
      rintro (_ | _)
      · exact ⟨{t},
          { toFun x := x ⟨t, by simp⟩
            map_add' x y := by simp
            map_smul' a x := by simp }, by simp⟩
      · exact ⟨{t, d},
          { toFun x := x ⟨d, by simp⟩ - c * x ⟨t, by simp⟩
            map_add' x y := by simp; ring
            map_smul' a x := by simp; ring }, by simp⟩
    · intro _; exact mX t
    · intro _; exact (mX d).sub ((mX t).const_mul c)
    · intro _ _
      rw [covariance_fun_sub_right, covariance_const_mul_right, hG.covariance_eval,
        hG.covariance_eval, min_self]
      · linarith
      all_goals first
        | exact (hG.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        | exact (hG.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul c
  exact key.comp (φ := fun f => f ()) (ψ := fun f => f ()) (by fun_prop : Measurable fun f : Unit → ℝ => f ())
    (by fun_prop : Measurable fun f : Unit → ℝ => f ())

/-- indicator of the event that the grid index is k -/
noncomputable def J (n k : ℕ) (x : ℝ) : ℝ≥0∞ := if gN n x = k then 1 else 0

lemma measurable_J (n k : ℕ) : Measurable (J n k) := by
  unfold J
  exact Measurable.ite ((measurable_gN n) (measurableSet_singleton k)) measurable_const
    measurable_const

lemma grid_le (n k : ℕ) (x : ℝ) (h : gN n x = k) :
    (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (x ^ 2) + 1 := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have h1 : (k : ℝ) ≤ (⌈x ^ 2 * 2 ^ n⌉₊ : ℝ) := by
    have h0 : gN n x ≤ ⌈x ^ 2 * 2 ^ n⌉₊ := by unfold gN; exact min_le_left _ _
    rw [← h]
    exact_mod_cast h0
  have h2 := Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg x) (by positivity : (0 : ℝ) ≤ 2 ^ n))
  nlinarith

lemma term_bound (hB : IsBrownianReal W P) (t : ℝ≥0) (n k : ℕ) :
    ∫⁻ ω, J n k (W t ω) * ENNReal.ofReal (W ((k : ℝ≥0) / 2 ^ n) ω ^ 2) ∂P ≤
      ∫⁻ ω, J n k (W t ω) * (6 * ENNReal.ofReal (W t ω ^ 2) + ((4 * t + 4 : ℝ≥0) : ℝ≥0∞)) ∂P := by
  have mX := fun s => hB.aemeasurable s
  set d : ℝ≥0 := (k : ℝ≥0) / 2 ^ n with hd
  set c : ℝ := ((min t d : ℝ≥0) : ℝ) / t with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · rw [hcdef, h0, div_zero]; norm_num
    · have ht : (0 : ℝ) < t := lt_of_le_of_ne t.2 (Ne.symm h0)
      rw [hcdef, div_le_one ht]
      exact_mod_cast min_le_left t d
  have hct : c * (t : ℝ) = ((min t d : ℝ≥0) : ℝ) := by
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · have : t = 0 := by exact_mod_cast h0
      simp [this]
    · rw [hcdef, div_mul_cancel₀ _ h0]
  have hcc : c ^ 2 ≤ 1 := by nlinarith
  have hind := indep_aux hB t d c hct
  set Z : Ω → ℝ := fun ω => W d ω - c * W t ω with hZ
  have mZ : AEMeasurable Z P := (mX d).sub ((mX t).const_mul c)
  have mJ : AEMeasurable (fun ω => J n k (W t ω)) P := (measurable_J n k).comp_aemeasurable (mX t)
  have msq : ∀ Y : Ω → ℝ, AEMeasurable Y P → AEMeasurable (fun ω => ENNReal.ofReal (Y ω ^ 2)) P :=
    fun Y hY => (hY.pow_const 2).ennreal_ofReal
  have m2 : AEMeasurable (fun ω => 2 * (J n k (W t ω) * ENNReal.ofReal (W t ω ^ 2))) P :=
    (mJ.mul (msq _ (mX t))).const_mul 2
  have m3 : AEMeasurable (fun ω => 2 * ENNReal.ofReal (W d ω ^ 2)) P :=
    (msq _ (mX d)).const_mul 2
  have p1 : ∀ ω, ENNReal.ofReal (W d ω ^ 2) ≤
      2 * ENNReal.ofReal (W t ω ^ 2) + 2 * ENNReal.ofReal (Z ω ^ 2) := by
    intro ω
    apply of_le
    have : W d ω = Z ω + c * W t ω := by simp [hZ]
    rw [this]
    nlinarith [sq_nonneg (Z ω - c * W t ω), mul_nonneg (sub_nonneg.mpr hcc) (sq_nonneg (W t ω))]
  have p2 : ∀ ω, ENNReal.ofReal (Z ω ^ 2) ≤
      2 * ENNReal.ofReal (W d ω ^ 2) + 2 * ENNReal.ofReal (W t ω ^ 2) := by
    intro ω
    apply of_le
    simp only [hZ]
    nlinarith [sq_nonneg (W d ω + c * W t ω), mul_nonneg (sub_nonneg.mpr hcc) (sq_nonneg (W t ω))]
  have EZ : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P ≤ 2 * (d : ℝ≥0∞) + 2 * (t : ℝ≥0∞) := by
    calc ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P
        ≤ ∫⁻ ω, (2 * ENNReal.ofReal (W d ω ^ 2) + 2 * ENNReal.ofReal (W t ω ^ 2)) ∂P :=
          lintegral_mono p2
      _ = _ := by
          rw [lintegral_add_left' m3,
            lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
            second_moment hB, second_moment hB]
  have hfac : ∫⁻ ω, J n k (W t ω) * ENNReal.ofReal (Z ω ^ 2) ∂P =
      (∫⁻ ω, J n k (W t ω) ∂P) * ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' mJ (msq Z mZ)
      (hind.comp (measurable_J n k) (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 2)))
  calc ∫⁻ ω, J n k (W t ω) * ENNReal.ofReal (W d ω ^ 2) ∂P
      ≤ ∫⁻ ω, (2 * (J n k (W t ω) * ENNReal.ofReal (W t ω ^ 2)) +
          2 * (J n k (W t ω) * ENNReal.ofReal (Z ω ^ 2))) ∂P := by
        refine lintegral_mono fun ω => ?_
        calc J n k (W t ω) * ENNReal.ofReal (W d ω ^ 2)
            ≤ J n k (W t ω) * (2 * ENNReal.ofReal (W t ω ^ 2) + 2 * ENNReal.ofReal (Z ω ^ 2)) := by
              gcongr; exact p1 ω
          _ = _ := by ring
    _ = 2 * ∫⁻ ω, J n k (W t ω) * ENNReal.ofReal (W t ω ^ 2) ∂P +
          2 * ((∫⁻ ω, J n k (W t ω) ∂P) * ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) := by
        rw [lintegral_add_left' m2,
          lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp), hfac]
    _ ≤ 2 * ∫⁻ ω, J n k (W t ω) * ENNReal.ofReal (W t ω ^ 2) ∂P +
          2 * ((∫⁻ ω, J n k (W t ω) ∂P) * (2 * (d : ℝ≥0∞) + 2 * (t : ℝ≥0∞))) := by
        gcongr
    _ = ∫⁻ ω, (2 * (J n k (W t ω) * ENNReal.ofReal (W t ω ^ 2)) +
          2 * (J n k (W t ω) * (2 * (d : ℝ≥0∞) + 2 * (t : ℝ≥0∞)))) ∂P := by
        rw [lintegral_add_left' m2,
          lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
          lintegral_mul_const' _ _ (by simp [ENNReal.mul_eq_top])]
    _ ≤ _ := by
        refine lintegral_mono fun ω => ?_
        by_cases h : gN n (W t ω) = k
        · have hg := grid_le n k (W t ω) h
          rw [← hd] at hg
          simp only [J, if_pos h, one_mul]
          push_cast
          calc 2 * ENNReal.ofReal (W t ω ^ 2) + 2 * (2 * (d : ℝ≥0∞) + 2 * (t : ℝ≥0∞))
              ≤ 2 * ENNReal.ofReal (W t ω ^ 2) +
                2 * (2 * (ENNReal.ofReal (W t ω ^ 2) + 1) + 2 * (t : ℝ≥0∞)) := by gcongr
            _ = _ := by ring
        · simp [J, if_neg h]

/-- A uniform L2 bound for the approximations. Write W d = c W t + Z with c = min d t / t and
Z = W d - c W t independent of W t; on the event (grid index = k), d = k / 2 ^ n is at most
W t ^ 2 + 1, and E[Z ^ 2] is at most 2 d + 2 t. -/
lemma l2bound (hB : IsBrownianReal W P) (t : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, ‖XN W t n ω‖ₑ ^ 2 ∂P ≤ ((10 * t + 4 : ℝ≥0) : ℝ≥0∞) := by
  have mX := fun s => hB.aemeasurable s
  have mJ : ∀ k, AEMeasurable (fun ω => J n k (W t ω)) P :=
    fun k => (measurable_J n k).comp_aemeasurable (mX t)
  have msq : ∀ s, AEMeasurable (fun ω => ENNReal.ofReal (W s ω ^ 2)) P :=
    fun s => ((mX s).pow_const 2).ennreal_ofReal
  have hsum : ∀ (f : ℕ → Ω → ℝ≥0∞) (ω : Ω),
      ∑ k ∈ Finset.range (n * 2 ^ n + 1), J n k (W t ω) * f k ω = f (gN n (W t ω)) ω := by
    intro f ω
    simp only [J, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (gN_le n _)))]
  have e1 : ∀ ω, ‖XN W t n ω‖ₑ ^ 2 = ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      J n k (W t ω) * ENNReal.ofReal (W ((k : ℝ≥0) / 2 ^ n) ω ^ 2) := by
    intro ω
    rw [hsum (fun k ω => ENNReal.ofReal (W ((k : ℝ≥0) / 2 ^ n) ω ^ 2)) ω, esq]
    rfl
  have m1 : ∀ k ∈ Finset.range (n * 2 ^ n + 1), AEMeasurable
      (fun ω => J n k (W t ω) * ENNReal.ofReal (W ((k : ℝ≥0) / 2 ^ n) ω ^ 2)) P :=
    fun k _ => (mJ k).mul (msq _)
  have m6 : AEMeasurable (fun ω => 6 * ENNReal.ofReal (W t ω ^ 2)) P := (msq t).const_mul 6
  have m7 : ∀ k ∈ Finset.range (n * 2 ^ n + 1), AEMeasurable (fun ω => J n k (W t ω) *
      (6 * ENNReal.ofReal (W t ω ^ 2) + ((4 * t + 4 : ℝ≥0) : ℝ≥0∞))) P :=
    fun k _ => (mJ k).mul (m6.add_const _)
  simp_rw [e1]
  rw [lintegral_finsetSum' _ m1]
  calc ∑ k ∈ Finset.range (n * 2 ^ n + 1),
        ∫⁻ ω, J n k (W t ω) * ENNReal.ofReal (W ((k : ℝ≥0) / 2 ^ n) ω ^ 2) ∂P
      ≤ ∑ k ∈ Finset.range (n * 2 ^ n + 1), ∫⁻ ω, J n k (W t ω) *
          (6 * ENNReal.ofReal (W t ω ^ 2) + ((4 * t + 4 : ℝ≥0) : ℝ≥0∞)) ∂P :=
        Finset.sum_le_sum fun k _ => term_bound hB t n k
    _ = ∫⁻ ω, (6 * ENNReal.ofReal (W t ω ^ 2) + ((4 * t + 4 : ℝ≥0) : ℝ≥0∞)) ∂P := by
        rw [← lintegral_finsetSum' _ m7]
        simp_rw [hsum (fun _ ω => 6 * ENNReal.ofReal (W t ω ^ 2) + ((4 * t + 4 : ℝ≥0) : ℝ≥0∞))]
    _ = ((10 * t + 4 : ℝ≥0) : ℝ≥0∞) := by
        rw [lintegral_add_left' m6, lintegral_const_mul' _ _ (by simp),
          second_moment hB, lintegral_const, measure_univ, mul_one]
        push_cast
        ring

lemma ui (hB : IsBrownianReal W P) (t : ℝ≥0) :
    UniformIntegrable (XN W t) 1 P :=
  ui_of_l2 _ (meas hB t) _ (l2bound hB t)

end OMA.P_mo_144585

open OMA.P_mo_144585 Topology in
theorem OMA.solution : type_of% @OMA.S_mo_144585.main := by
  intro Ω _ P _ W hB t
  have hc := conv hB t
  have hu := ui hB t
  have hint : MeasureTheory.Integrable (X W t) P := hu.integrable_of_ae_tendsto hc
  refine ⟨hint, ?_⟩
  have hL := MeasureTheory.tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => meas hB t n) (MeasureTheory.memLp_one_iff_integrable.mpr hint) hu.2.1 hc
  have hlim : Filter.Tendsto (fun n => ∫ ω, XN W t n ω ∂P) Filter.atTop
      (𝓝 (∫ ω, X W t ω ∂P)) := by
    refine MeasureTheory.tendsto_integral_of_L1 _ hint.1
      (Filter.Eventually.of_forall fun n => ?_) ?_
    · exact MeasureTheory.memLp_one_iff_integrable.mp (hu.memLp n)
    · simpa [MeasureTheory.eLpNorm_one_eq_lintegral_enorm] using hL
  have h0 : Filter.Tendsto (fun n => ∫ ω, XN W t n ω ∂P) Filter.atTop (𝓝 0) := by
    simp only [sym hB t]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim h0
