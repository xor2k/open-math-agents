import OMAStatements.S_mo_234526
import Mathlib

/-!
The fourth derivative of the Puiseux term grows like `‖z‖ ^ (-3 / 2)`. A
polynomial weight that vanishes to order four at both endpoints permits four
integrations by parts on a vertical segment. A second integral with the
conjugate weight gives a sum with nonnegative terms and bounds each coefficient.
On the negative real axis the normalized fourth derivative has a nonzero limit,
which rules out coefficients of order `o(n ^ (-7 / 2))`.
-/

open Filter Topology Set MeasureTheory Complex
open scoped Interval

noncomputable section

namespace OMA.P_mo_234526

private def left : Set ℂ := {z | z.re < 0}

private lemma open_left : IsOpen left := isOpen_lt Complex.continuous_re continuous_const

private def coefficient : ℕ → ℂ
  | 0 => 1
  | k + 1 => coefficient k * ((k : ℂ) - 5 / 2)

private def branch (z : ℂ) : ℂ := (-z) ^ (5 / 2 : ℂ)

private lemma branch_deriv (k : ℕ) {z : ℂ} (hz : z ∈ left) :
    iteratedDeriv k branch z = coefficient k * (-z) ^ (((5 / 2 : ℝ) - k : ℝ) : ℂ) := by
  induction k generalizing z with
  | zero => simp [branch, coefficient]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k branch =ᶠ[𝓝 z]
        (fun w : ℂ => coefficient k * (-w) ^ (((5 / 2 : ℝ) - k : ℝ) : ℂ)) :=
      (show ∀ᶠ w in 𝓝 z, w ∈ left from open_left.mem_nhds hz).mono fun _ hw => ih hw
    rw [he.deriv_eq]
    have hs : -z ∈ Complex.slitPlane := by
      exact Or.inl (by simpa [left] using hz)
    have hd := (((hasDerivAt_id z).neg.cpow_const hs :
      HasDerivAt (fun w : ℂ => (-w) ^ (((5 / 2 : ℝ) - k : ℝ) : ℂ))
        ((((5 / 2 : ℝ) - k : ℝ) : ℂ) * (-z) ^ ((((5 / 2 : ℝ) - k : ℝ) : ℂ) - 1) * -1)
        z).const_mul (coefficient k)).deriv
    simp only [Pi.neg_apply, id_eq] at hd
    rw [hd, coefficient]
    push_cast
    rw [show (5 / 2 : ℂ) - (k + 1) = 5 / 2 - k - 1 by ring]
    ring

private lemma branch_analytic {z : ℂ} (hz : z ∈ left) : AnalyticAt ℂ branch z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [open_left.mem_nhds hz] with w hw
  exact ((differentiableAt_id.neg : DifferentiableAt ℂ (fun w : ℂ => -w) w).cpow_const
    (Or.inl (by simpa [left] using hw)))

private lemma expansion_deriv {F P B : ℂ → ℂ} {z : ℂ} (k : ℕ) (hz : z ∈ left)
    (hp : AnalyticAt ℂ P z) (hb : AnalyticAt ℂ B z)
    (he : F =ᶠ[𝓝 z] fun w => P w + branch w * B w) :
    iteratedDeriv k F z = iteratedDeriv k P z +
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
        (coefficient i * (-z) ^ (((5 / 2 : ℝ) - i : ℝ) : ℂ)) *
        iteratedDeriv (k - i) B z := by
  have ha := branch_analytic hz
  rw [he.iteratedDeriv_eq]
  change iteratedDeriv k (P + branch * B) z = _
  rw [iteratedDeriv_add hp.contDiffAt (ha.mul hb).contDiffAt,
    iteratedDeriv_mul ha.contDiffAt hb.contDiffAt]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [branch_deriv i hz])

private lemma local_expansion {F P B : ℂ → ℂ}
    (hp : AnalyticAt ℂ P 0) (hb : AnalyticAt ℂ B 0)
    (he : ∀ᶠ z in 𝓝[left] 0, F z = P z + branch z * B z) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z : ℂ, ‖z‖ < r → z ∈ left →
      AnalyticAt ℂ P z ∧ AnalyticAt ℂ B z ∧
        (F =ᶠ[𝓝 z] fun w => P w + branch w * B w) := by
  have hball : ∀ᶠ z : ℂ in 𝓝 0,
      (z ∈ left → F z = P z + branch z * B z) ∧
        AnalyticAt ℂ P z ∧ AnalyticAt ℂ B z :=
    (eventually_nhdsWithin_iff.mp he).and (hp.eventually_analyticAt.and hb.eventually_analyticAt)
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff_ball.mp hball
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, ?_⟩
  intro z hz hleft
  have hz' : z ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hz.trans_le (min_le_left r 1)
  obtain ⟨_, hzp, hzb⟩ := hR z hz'
  refine ⟨hzp, hzb, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hz', open_left.mem_nhds hleft] with w hw hw'
  exact (hR w hw).1 hw'

private def moment (a : ℕ → ℝ) (k : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  a m * (m : ℝ) ^ k * Real.exp (m * c)

private def cmoment (a : ℕ → ℝ) (k : ℕ) (z : ℂ) (m : ℕ) : ℂ :=
  (a m : ℂ) * (m : ℂ) ^ k * Complex.exp (m * z)

private lemma cmoment_ofReal (a : ℕ → ℝ) (k : ℕ) (c : ℝ) (m : ℕ) :
    cmoment a k (c : ℂ) m = (moment a k c m : ℂ) := by
  simp only [cmoment, moment, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_exp]

private lemma norm_cmoment {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (k : ℕ) (z : ℂ) (m : ℕ) : ‖cmoment a k z m‖ = moment a k z.re m := by
  simp [cmoment, moment, norm_pow, Complex.norm_exp, abs_of_nonneg (ha m),
    Complex.mul_re]

private lemma summable_moment {a : ℕ → ℝ} {F : ℂ → ℂ} (ha : ∀ m, 0 ≤ a m)
    (hF : ∀ z ∈ left, HasSum (cmoment a 0 z) (F z))
    (k : ℕ) {c : ℝ} (hc : c < 0) : Summable (moment a k c) := by
  have hs : Summable (moment a 0 (c / 2)) := by
    apply Complex.summable_ofReal.mp
    apply (hF ((c / 2 : ℝ) : ℂ) (by change c / 2 < 0; linarith)).summable.congr
    exact cmoment_ofReal a 0 (c / 2)
  have hC (m : ℕ) : a m * Real.exp (m * (c / 2)) ≤ ∑' i, moment a 0 (c / 2) i := by
    simpa [moment] using hs.le_tsum m (fun i _ => by have := ha i; unfold moment; positivity)
  have hg := (Real.summable_pow_mul_exp_neg_nat_mul k (r := -c / 2) (by linarith)).mul_left
    (∑' i, moment a 0 (c / 2) i)
  apply hg.of_nonneg_of_le (fun m => by have := ha m; unfold moment; positivity)
  intro m
  have h := mul_le_mul_of_nonneg_right (hC m)
    (show 0 ≤ (m : ℝ) ^ k * Real.exp (-(-c / 2) * m) by positivity)
  have hex : m * (c / 2) + -(-c / 2) * (m : ℝ) = m * c := by ring
  rw [mul_mul_mul_comm, ← Real.exp_add, hex] at h
  exact h

private lemma cmoment_hasDerivAt (a : ℕ → ℝ) (k m : ℕ) (z : ℂ) :
    HasDerivAt (fun w => cmoment a k w m) (cmoment a (k + 1) z m) z := by
  have h := (((hasDerivAt_id z).const_mul (m : ℂ)).cexp.const_mul
    ((a m : ℂ) * (m : ℂ) ^ k))
  have he : cmoment a (k + 1) z m =
      (a m : ℂ) * (m : ℂ) ^ k * (Complex.exp ((m : ℂ) * z) * ((m : ℂ) * 1)) := by
    simp only [cmoment, pow_succ]
    ring
  rw [he]
  exact h

private lemma hasSum_deriv_series {a : ℕ → ℝ} {F : ℂ → ℂ} (ha : ∀ m, 0 ≤ a m)
    (hF : ∀ z ∈ left, HasSum (cmoment a 0 z) (F z))
    (k : ℕ) {z : ℂ} (hz : z ∈ left) :
    HasSum (cmoment a k z) (iteratedDeriv k F z) := by
  induction k generalizing z with
  | zero => simpa only [iteratedDeriv_zero] using hF z hz
  | succ k ih =>
    let U : Set ℂ := {w | w.re < z.re / 2}
    have hU : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
    have hz0 : z.re < 0 := hz
    have hzU : z ∈ U := by change z.re < z.re / 2; linarith
    have he : iteratedDeriv k F =ᶠ[𝓝 z] fun w => ∑' m, cmoment a k w m := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      have hw' : w.re < z.re / 2 := hw
      exact (ih (show w ∈ left from by change w.re < 0; linarith)).tsum_eq.symm
    rw [iteratedDeriv_succ, he.deriv_eq]
    have hs := summable_moment ha hF k (c := z.re / 2) (by linarith)
    have h := Complex.hasSum_deriv_of_summable_norm (F := fun m w => cmoment a k w m)
      hs (fun m w _ => (cmoment_hasDerivAt a k m w).differentiableAt.differentiableWithinAt)
      hU (fun m w hw => ?_) hzU
    · simpa only [(cmoment_hasDerivAt a k _ _).deriv] using h
    · rw [norm_cmoment ha]
      have hw' : w.re < z.re / 2 := hw
      have := ha m
      unfold moment
      gcongr

private lemma analytic_iterated {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 ℂ] {f : 𝕜 → ℂ} {z : 𝕜} (h : AnalyticAt 𝕜 f z)
    (k : ℕ) : AnalyticAt 𝕜 (iteratedDeriv k f) z := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv

private lemma normalized_deriv_limit {F P B : ℂ → ℂ}
    (hp : AnalyticAt ℂ P 0) (hb : AnalyticAt ℂ B 0)
    (he : ∀ᶠ z in 𝓝[left] 0, F z = P z + branch z * B z) :
    Tendsto (fun x : ℝ => (↑(x ^ (3 / 2 : ℝ)) : ℂ) * iteratedDeriv 4 F (-(x : ℂ)))
      (𝓝[>] 0) (𝓝 (coefficient 4 * B 0)) := by
  obtain ⟨r, hr, _, hloc⟩ := local_expansion hp hb he
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hx0 : Tendsto (fun x : ℝ => -(x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => -(x : ℂ)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hP : Tendsto (fun x : ℝ => iteratedDeriv 4 P (-(x : ℂ)))
      (𝓝[>] 0) (𝓝 (iteratedDeriv 4 P 0)) := by
    exact (analytic_iterated hp 4).continuousAt.tendsto.comp hx0
  have hpow : Tendsto (fun x : ℝ => (↑(x ^ (3 / 2 : ℝ)) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => (↑(x ^ (3 / 2 : ℝ)) : ℂ)) 0 := by
      exact Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
    simpa [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  let term (i : ℕ) (x : ℝ) : ℂ :=
    ((4 : ℕ).choose i : ℂ) * coefficient i * (x : ℂ) ^ (4 - i) *
      iteratedDeriv (4 - i) B (-(x : ℂ))
  have ht (i : ℕ) : Tendsto (term i) (𝓝[>] 0) (𝓝 (term i 0)) := by
    have hc : ContinuousAt (term i) 0 :=
      (continuousAt_const.mul (Complex.continuous_ofReal.pow _).continuousAt).mul
        ((analytic_iterated hb (4 - i)).continuousAt.comp_of_eq
          (by fun_prop : ContinuousAt (fun x : ℝ => -(x : ℂ)) 0) (by simp))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : ∑ i ∈ Finset.range 5, term i 0 = coefficient 4 * B 0 := by
    rw [show Finset.range 5 = insert 4 (Finset.range 4) by ext i; simp; omega,
      Finset.sum_insert (by simp)]
    have hz : ∑ i ∈ Finset.range 4, term i 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hn : 4 - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp [term, zero_pow hn]
    rw [hz, add_zero]
    simp [term, iteratedDeriv_zero]
  have hlim := (hpow.mul hP).add (tendsto_finsetSum (Finset.range 5) fun i _ => ht i)
  rw [hsum, zero_mul, zero_add] at hlim
  refine hlim.congr' ?_
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x < r :=
    nhdsWithin_le_nhds (Iio_mem_nhds hr)
  filter_upwards [hpos, hsmall] with x hx hxr
  have hz : (-(x : ℂ)) ∈ left := by simpa [left] using hx
  obtain ⟨hpa, hba, hea⟩ := hloc _ (by simpa [abs_of_pos hx] using hxr) hz
  rw [expansion_deriv 4 hz hpa hba hea, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have heq : (3 / 2 : ℝ) + (5 / 2 - i) = ((4 - i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hin]
    ring
  have hpows : (↑(x ^ (3 / 2 : ℝ)) : ℂ) *
      (x : ℂ) ^ (((5 / 2 : ℝ) - i : ℝ) : ℂ) = (x : ℂ) ^ (4 - i) := by
    rw [← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, ← Real.rpow_add hx, heq,
      Real.rpow_natCast, Complex.ofReal_pow]
  unfold term
  rw [neg_neg, ← hpows]
  ring

private def scaled (a : ℕ → ℝ) (m : ℕ) : ℝ := (m : ℝ) ^ (7 / 2 : ℝ) * a m

private lemma normalized_term_le {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    x ^ (3 / 2 : ℝ) * moment a 4 (-x) m ≤
      (x * scaled a m) * Real.exp ((m : ℝ) * (-x / 2)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let u : ℝ := m * x
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hex : u ^ (1 / 2 : ℝ) ≤ Real.exp (u / 2) := by
    rw [show u / 2 = u * (1 / 2) by ring, Real.exp_mul]
    exact Real.rpow_le_rpow hu (by linarith [Real.add_one_le_exp u]) (by norm_num)
  have he₁ : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1; norm_num
  have he₂ : (m : ℝ) ^ (4 : ℕ) = (m : ℝ) ^ (7 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hm', ← Real.rpow_natCast]
    congr 1; norm_num
  calc
    _ = (x * scaled a m) * u ^ (1 / 2 : ℝ) * Real.exp (-u) := by
      rw [he₁, moment, he₂, scaled, show (m : ℝ) * -x = -u by simp [u],
        show u ^ (1 / 2 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) from
          Real.mul_rpow hm'.le hx.le]
      ring
    _ ≤ (x * scaled a m) * Real.exp (u / 2) * Real.exp (-u) := by
      have := ha m
      gcongr
      unfold scaled
      positivity
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [u]
      ring

private lemma geometric_bound {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    x * (∑' m : ℕ, Real.exp ((m : ℝ) * (-x / 2))) ≤ 3 := by
  have hneg : -x / 2 < 0 := by linarith
  simp_rw [Real.exp_nat_mul]
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hneg),
    ← div_eq_mul_inv]
  have hden : 0 < 1 - Real.exp (-x / 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)
  have haux : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have heq : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, show -x / 2 + x / 2 = 0 by ring, Real.exp_zero]
  have hle := mul_le_mul_of_nonneg_left haux (Real.exp_pos (-x / 2)).le
  rw [heq] at hle
  apply (div_le_iff₀ hden).2
  have he : Real.exp (-x / 2) ≤ 1 := (Real.exp_lt_one_iff.mpr hneg).le
  nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr he)]

/-- A vanishing limsup makes the normalized fourth moment tend to zero.
The finitely many initial terms vanish individually and the tail is bounded
by a geometric series. -/
private lemma normalized_series_zero {a : ℕ → ℝ} {F : ℂ → ℂ} (ha : ∀ m, 0 ≤ a m)
    (hF : ∀ z ∈ left, HasSum (cmoment a 0 z) (F z))
    (hzero : limsup (fun m => ENNReal.ofReal (scaled a m)) atTop = 0) :
    Tendsto (fun x : ℝ => ‖(↑(x ^ (3 / 2 : ℝ)) : ℂ) * iteratedDeriv 4 F (-(x : ℂ))‖)
      (𝓝[>] 0) (𝓝 0) := by
  let term (x : ℝ) (m : ℕ) := x ^ (3 / 2 : ℝ) * moment a 4 (-x) m
  have hs (x : ℝ) (hx : 0 < x) : Summable (term x) :=
    (summable_moment ha hF 4 (neg_neg_of_pos hx)).mul_left _
  have hn (x : ℝ) (hx : 0 < x) :
      ‖(↑(x ^ (3 / 2 : ℝ)) : ℂ) * iteratedDeriv 4 F (-(x : ℂ))‖ =
      ∑' m, term x m := by
    have hz : (-(x : ℂ)) ∈ left := by simpa [left] using hx
    have h := (hasSum_deriv_series ha hF 4 hz).tsum_eq
    rw [show -(x : ℂ) = ((-x : ℝ) : ℂ) by simp] at h
    simp_rw [cmoment_ofReal, ← Complex.ofReal_tsum] at h
    rw [← Complex.ofReal_neg, ← h, ← Complex.ofReal_mul, Complex.norm_real, ← tsum_mul_left]
    exact abs_of_nonneg (tsum_nonneg fun m => by have := ha m; unfold moment; positivity)
  have ht (m : ℕ) : Tendsto (fun x => term x m) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => term x m) 0 :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).mul
        (by unfold moment; fun_prop)
    simpa [term, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsmall : 0 < ε / 6 := by positivity
  have hev : ∀ᶠ m in atTop, scaled a m < ε / 6 := by
    have he := eventually_lt_of_limsup_lt (f := atTop) (u := fun m => ENNReal.ofReal (scaled a m))
      (b := ENNReal.ofReal (ε / 6)) (by rw [hzero]; exact ENNReal.ofReal_pos.mpr hsmall)
    exact he.mono (fun _ hm => (ENNReal.ofReal_lt_ofReal_iff hsmall).mp hm)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let K := max N 1
  have hp := tendsto_finsetSum (Finset.range K) (fun m _ => ht m)
  simp only [Finset.sum_const_zero] at hp
  have hp' : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∑ m ∈ Finset.range K, term x m < ε / 2 :=
    hp.eventually (gt_mem_nhds (by positivity))
  have hxpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hxsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hp', hxpos, hxsmall] with x hprefix hx hx₁
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hn x hx,
    ← (hs x hx).sum_add_tsum_nat_add K]
  have hg := Real.summable_exp_nat_mul_iff.mpr (show -x / 2 < 0 by linarith)
  have htail :
      (∑' m : ℕ, term x (m + K)) ≤
        (x * (ε / 6)) * ∑' m : ℕ, Real.exp ((m : ℝ) * (-x / 2)) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff K).mpr (hs x hx)) (hg.mul_left _)
    intro m
    have hm : K ≤ m + K := Nat.le_add_left _ _
    have hmN : N ≤ m + K := (le_max_left N 1).trans hm
    have hm0 : 0 < m + K := (Nat.zero_lt_one.trans_le (le_max_right N 1)).trans_le hm
    refine (normalized_term_le ha hx hm0).trans ?_
    have hcast : (m : ℝ) ≤ ((m + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m K
    have ha' := ha (m + K)
    have hnm : 0 ≤ scaled a (m + K) := by unfold scaled; positivity
    have hneg : -x / 2 ≤ 0 := by linarith
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (hN _ hmN).le hx.le
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hcast hneg)
    · positivity
    · positivity
  have hb := geometric_bound hx hx₁.le
  have he := mul_le_mul_of_nonneg_left hb hsmall.le
  nlinarith

private lemma weighted_sum_bound (k : ℕ) (u v : ℕ → ℂ) {M N : ℝ}
    (hu : ∀ i ≤ k, ‖u i‖ ≤ M) (hv : ∀ i ≤ k, ‖v i‖ ≤ N) :
    ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * u i * v (k - i)‖ ≤
      (2 : ℝ) ^ k * M * N := by
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), ‖(k.choose i : ℂ) * u i * v (k - i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M * N := by
      apply Finset.sum_le_sum
      intro i hi
      have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hM : 0 ≤ M := (norm_nonneg _).trans (hu 0 (Nat.zero_le k))
      gcongr
      · exact hu i hik
      · exact hv (k - i) (Nat.sub_le _ _)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private lemma exists_local_deriv_bound {F P B : ℂ → ℂ}
    (hp : AnalyticAt ℂ P 0) (hb : AnalyticAt ℂ B 0)
    (he : ∀ᶠ z in 𝓝[left] 0, F z = P z + branch z * B z) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ z : ℂ, ‖z‖ < r → z ∈ left →
      AnalyticAt ℂ F z ∧ ∀ k ≤ 4, ‖iteratedDeriv k F z‖ ≤ C * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  obtain ⟨r, hr, hr₁, hloc⟩ := local_expansion hp hb he
  let M := 1 + ∑ j ∈ Finset.range 5, (‖iteratedDeriv j P 0‖ + ‖iteratedDeriv j B 0‖)
  let N := 1 + ∑ j ∈ Finset.range 5, ‖coefficient j‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hm (j : ℕ) (hj : j ∈ Finset.range 5) :
      ‖iteratedDeriv j P 0‖ < M ∧ ‖iteratedDeriv j B 0‖ < M := by
    have := Finset.single_le_sum (f := fun j => ‖iteratedDeriv j P 0‖ + ‖iteratedDeriv j B 0‖)
      (fun i _ => by positivity) hj
    dsimp [M]
    constructor <;> linarith [norm_nonneg (iteratedDeriv j P 0), norm_nonneg (iteratedDeriv j B 0)]
  have hevents : ∀ᶠ z : ℂ in 𝓝 0, ∀ j ∈ Finset.range 5,
      ‖iteratedDeriv j P z‖ < M ∧ ‖iteratedDeriv j B z‖ < M := by
    apply (eventually_all_finset _).2
    intro j hj
    exact (((analytic_iterated hp j).continuousAt.norm.tendsto.eventually (Iio_mem_nhds (hm j hj).1)).and
      ((analytic_iterated hb j).continuousAt.norm.tendsto.eventually (Iio_mem_nhds (hm j hj).2)))
  obtain ⟨s, hs, hS⟩ := Metric.eventually_nhds_iff_ball.mp hevents
  refine ⟨min r s, M + 16 * N * M, lt_min hr hs, by positivity, ?_⟩
  intro z hz hleft
  have hzr := hz.trans_le (min_le_left r s)
  have hz₁ := hzr.trans_le hr₁
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (by rintro rfl; simp [left] at hleft)
  obtain ⟨hP, hB, hE⟩ := hloc z hzr hleft
  have hS' := hS z (by simpa [Metric.mem_ball, dist_zero_right] using hz.trans_le (min_le_right r s))
  refine ⟨(hP.add ((branch_analytic hleft).mul hB)).congr hE.symm, ?_⟩
  intro k hk
  let R := ‖z‖ ^ (-(3 / 2) : ℝ)
  have hR : 1 ≤ R := by
    calc
      1 = (1 : ℝ) ^ (-(3 / 2) : ℝ) := by simp
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hzpos hz₁.le (by norm_num)
  have hbranch (i : ℕ) (hi : i ≤ k) :
      ‖coefficient i * (-z) ^ (((5 / 2 : ℝ) - i : ℝ) : ℂ)‖ ≤ N * R := by
    have hi₄ := hi.trans hk
    have hir : i ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
    have hci : ‖coefficient i‖ ≤ N := by
      have := Finset.single_le_sum (f := fun i => ‖coefficient i‖) (fun _ _ => norm_nonneg _) hir
      dsimp [N]
      linarith
    have hie : (-(3 / 2) : ℝ) ≤ 5 / 2 - (i : ℝ) := by
      have hiR : (i : ℝ) ≤ 4 := by exact_mod_cast hi₄
      linarith
    rw [norm_mul, Complex.norm_cpow_real, norm_neg]
    exact mul_le_mul hci (Real.rpow_le_rpow_of_exponent_ge hzpos hz₁.le hie)
      (Real.rpow_nonneg (norm_nonneg _) _) hN.le
  have hP' : ‖iteratedDeriv k P z‖ ≤ M := (hS' k (Finset.mem_range.mpr (by omega))).1.le
  have hB' (i : ℕ) (hi : i ≤ k) : ‖iteratedDeriv i B z‖ ≤ M :=
    (hS' i (Finset.mem_range.mpr (by omega))).2.le
  have hpow : (2 : ℝ) ^ k ≤ 16 := by
    calc
      _ ≤ (2 : ℝ) ^ (4 : ℕ) := pow_le_pow_right₀ (by norm_num) hk
      _ = _ := by norm_num
  rw [expansion_deriv k hleft hP hB hE]
  calc
    _ ≤ ‖iteratedDeriv k P z‖ + _ := norm_add_le _ _
    _ ≤ M * R + (16 * N * M) * R := by
      apply add_le_add
      · exact hP'.trans (le_mul_of_one_le_right hM.le hR)
      · refine (weighted_sum_bound k _ _ hbranch hB').trans ?_
        calc
          _ ≤ 16 * (N * R) * M := by gcongr
          _ = _ := by ring
    _ = _ := by ring

private def weight (r t : ℝ) : ℝ := t ^ 4 * (r - t) ^ 4

private def bump (r : ℝ) (t : ℂ) : ℂ := t ^ 4 * ((r : ℂ) - t) ^ 4

private lemma bump_ofReal (r t : ℝ) : bump r (t : ℂ) = (weight r t : ℂ) := by
  simp [bump, weight]

private lemma bump_analytic (r : ℝ) (t : ℂ) : AnalyticAt ℂ (bump r) t := by
  unfold bump
  fun_prop

private lemma iteratedDeriv_bump_zero (r : ℝ) {k : ℕ} (hk : k < 4) :
    iteratedDeriv k (bump r) 0 = 0 ∧ iteratedDeriv k (bump r) (r : ℂ) = 0 := by
  have ht : 0 < 4 - k := by omega
  have he : k + (4 - k) = 4 := by omega
  obtain ⟨H, _, hH⟩ := iteratedDeriv_mul_pow_sub_of_analytic
    (k := k) (t := 4 - k) (z₀ := (0 : ℂ)) (R := bump r)
    (R₁ := fun z => ((r : ℂ) - z) ^ 4) (by fun_prop) (by simp [he, bump])
  obtain ⟨G, _, hG⟩ := iteratedDeriv_mul_pow_sub_of_analytic
    (k := k) (t := 4 - k) (z₀ := (r : ℂ)) (R := bump r)
    (R₁ := fun z => z ^ 4) (by fun_prop) (by intro z; rw [he]; unfold bump; ring)
  exact ⟨by rw [hH]; simp [zero_pow ht.ne'], by rw [hG]; simp [zero_pow ht.ne']⟩

private lemma exists_bump_bound (r : ℝ) : ∃ M : ℝ, 0 < M ∧
    ∀ k ≤ 4, ∀ t ∈ Icc 0 r, ‖iteratedDeriv k (bump r) (t : ℂ)‖ ≤ M := by
  classical
  have hb (k : ℕ) : ∃ C : ℝ, ∀ t ∈ Icc 0 r, ‖iteratedDeriv k (bump r) (t : ℂ)‖ ≤ C := by
    apply isCompact_Icc.exists_bound_of_continuousOn
    intro t _
    exact ((analytic_iterated (bump_analytic r (t : ℂ)) k).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  choose C hC using hb
  refine ⟨1 + ∑ k ∈ Finset.range 5, |C k|, by positivity, ?_⟩
  intro k hk t ht
  have hsum := Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i))
    (show k ∈ Finset.range 5 from Finset.mem_range.mpr (by omega))
  linarith [hC k t ht, le_abs_self (C k)]

private def line (x s : ℝ) (t : ℂ) : ℂ := -(x : ℂ) + (t - (s : ℂ)) * I

private lemma line_re (x s t : ℝ) : (line x s t).re = -x := by
  simp [line, Complex.mul_re]

private lemma line_im (x s t : ℝ) : (line x s t).im = t - s := by
  simp [line, Complex.mul_im]

private lemma line_left {x : ℝ} (hx : 0 < x) (s t : ℝ) : line x s t ∈ left := by
  change (line x s t).re < 0
  rw [line_re]
  linarith

private lemma line_norm_le {x r : ℝ} (hx : 0 < x) {s t : ℝ}
    (hs : s ∈ Icc 0 r) (ht : t ∈ Icc 0 r) : ‖line x s t‖ ≤ x + r := by
  calc
    _ ≤ ‖-(x : ℂ)‖ + ‖((t : ℂ) - (s : ℂ)) * I‖ := norm_add_le _ _
    _ = x + |t - s| := by
      simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
        ← Complex.ofReal_sub, norm_mul, Complex.norm_I, mul_one]
    _ ≤ _ := by
      have h : |t - s| ≤ r :=
        abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
      linarith

private lemma analytic_real_comp {f : ℂ → ℂ} {t : ℝ}
    (h : AnalyticAt ℂ f (t : ℂ)) : AnalyticAt ℝ (fun u : ℝ => f (u : ℂ)) t := by
  exact (h.restrictScalars (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.analyticAt (x := t))

private lemma iteratedDeriv_on_real {f : ℂ → ℂ} {t : ℝ}
    (hf : AnalyticAt ℂ f (t : ℂ)) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ => f (u : ℂ)) t = iteratedDeriv k f (t : ℂ) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : ∀ᶠ u : ℝ in 𝓝 t, AnalyticAt ℂ f (u : ℂ) :=
      Complex.continuous_ofReal.continuousAt.tendsto.eventually hf.eventually_analyticAt
    have he : iteratedDeriv k (fun u : ℝ => f (u : ℂ)) =ᶠ[𝓝 t]
        fun u : ℝ => iteratedDeriv k f (u : ℂ) := hev.mono fun _ hu => ih hu
    rw [he.deriv_eq]
    exact ((analytic_iterated hf k).differentiableAt.hasDerivAt.comp_ofReal).deriv

private lemma iteratedDeriv_line {f : ℂ → ℂ} {x s : ℝ} {t : ℂ}
    (hf : AnalyticAt ℂ f (line x s t)) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ => f (line x s w)) t =
      I ^ k * iteratedDeriv k f (line x s t) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hc : Continuous (line x s) := by unfold line; fun_prop
    have hev := hc.continuousAt.tendsto.eventually hf.eventually_analyticAt
    have he : iteratedDeriv k (fun w : ℂ => f (line x s w)) =ᶠ[𝓝 t]
        fun w => I ^ k * iteratedDeriv k f (line x s w) :=
      hev.mono fun _ hw => ih hw
    rw [he.deriv_eq]
    have hin : HasDerivAt (line x s) I t := by
      change HasDerivAt (fun w : ℂ => -(x : ℂ) + (w - (s : ℂ)) * I) I t
      simpa only [one_mul, id_eq] using
        (((hasDerivAt_id t).sub_const (s : ℂ)).mul_const I).const_add (-(x : ℂ))
    have hd := (((analytic_iterated hf k).differentiableAt.hasDerivAt.comp t hin).const_mul
      (I ^ k)).deriv
    rw [show (fun w => I ^ k * iteratedDeriv k f (line x s w)) =
        (fun w => I ^ k * (iteratedDeriv k f ∘ line x s) w) from rfl, hd, pow_succ]
    ring

private def wave (v t : ℝ) : ℂ := Complex.exp ((v : ℂ) * I * (t : ℂ))

private lemma wave_continuous (v : ℝ) : Continuous (wave v) := by unfold wave; fun_prop

private lemma norm_wave (v t : ℝ) : ‖wave v t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

private lemma wave_hasDerivAt (v t : ℝ) :
    HasDerivAt (wave v) (((v : ℂ) * I) * wave v t) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul ((v : ℂ) * I)).cexp).comp_ofReal
  have hh : HasDerivAt (fun u : ℝ => Complex.exp ((v : ℂ) * I * (u : ℂ)))
      (Complex.exp ((v : ℂ) * I * (t : ℂ)) * ((v : ℂ) * I)) t := by
    simpa only [mul_one, id_eq] using h
  unfold wave
  rw [mul_comm ((v : ℂ) * I)]
  exact hh

private def oscillatory (r v : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ t in 0..r, f t * wave v t

private lemma oscillatory_four {r v : ℝ} (hr : 0 ≤ r) {f : ℝ → ℂ}
    (hf : ∀ t ∈ Icc 0 r, AnalyticAt ℝ f t)
    (hzero : ∀ k < 4, iteratedDeriv k f 0 = 0 ∧ iteratedDeriv k f r = 0) :
    |v| ^ 4 * ‖oscillatory r v f‖ = ‖oscillatory r v (iteratedDeriv 4 f)‖ := by
  have hu (k : ℕ) : ContinuousOn (iteratedDeriv k f) (Icc 0 r) :=
    fun t ht => (analytic_iterated (hf t ht) k).continuousAt.continuousWithinAt
  have hstep (k : ℕ) (hk : k < 4) :
      |v| * ‖oscillatory r v (iteratedDeriv k f)‖ =
        ‖oscillatory r v (iteratedDeriv (k + 1) f)‖ := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := iteratedDeriv k f) (u' := iteratedDeriv (k + 1) f)
      (v := wave v) (v' := fun t => ((v : ℂ) * I) * wave v t)
      (by simpa only [uIcc_of_le hr] using hu k) (wave_continuous v).continuousOn
      (fun t ht => by
        rw [min_eq_left hr, max_eq_right hr] at ht
        rw [iteratedDeriv_succ]
        exact (analytic_iterated (hf t (Ioo_subset_Icc_self ht)) k).differentiableAt.hasDerivAt)
      (fun t _ => wave_hasDerivAt v t)
      ((hu (k + 1)).intervalIntegrable_of_Icc hr)
      ((continuous_const.mul (wave_continuous v)).intervalIntegrable _ _)
    rw [(hzero k hk).1, (hzero k hk).2, zero_mul, zero_mul, sub_self, zero_sub] at h
    have he : ((v : ℂ) * I) * oscillatory r v (iteratedDeriv k f) =
        -(oscillatory r v (iteratedDeriv (k + 1) f)) := by
      unfold oscillatory
      rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_congr fun t _ => by ring).trans h
    simpa [norm_mul] using congrArg (fun z : ℂ => ‖z‖) he
  have hiter (k : ℕ) (hk : k ≤ 4) :
      |v| ^ k * ‖oscillatory r v f‖ = ‖oscillatory r v (iteratedDeriv k f)‖ := by
    induction k with
    | zero => simp [iteratedDeriv_zero]
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih (by omega)]
      exact hstep k (by omega)
  exact hiter 4 le_rfl

private lemma shifted_power_integral {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) :
    (∫ t in 0..b, (x + t) ^ (-(3 / 2) : ℝ)) ≤ 2 * x ^ (-(1 / 2) : ℝ) := by
  let f (t : ℝ) := -2 * (x + t) ^ (-(1 / 2) : ℝ)
  have hd (t : ℝ) (ht : t ∈ uIcc 0 b) :
      HasDerivAt f ((x + t) ^ (-(3 / 2) : ℝ)) t := by
    have ht' : 0 ≤ t := (show t ∈ Icc 0 b by simpa only [uIcc_of_le hb] using ht).1
    have hxt : 0 < x + t := by linarith
    have h : HasDerivAt f
        (-2 * (1 * -(1 / 2 : ℝ) * (x + t) ^ (-(1 / 2 : ℝ) - 1))) t :=
      (((hasDerivAt_id t).const_add x).rpow_const
        (p := -(1 / 2 : ℝ)) (Or.inl hxt.ne')).const_mul (-2)
    convert h using 1
    rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2) by ring]
    ring
  have hc : ContinuousOn (fun t => (x + t) ^ (-(3 / 2) : ℝ)) (Icc 0 b) := by
    intro t ht
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1] :
      x + t ≠ 0))).comp_continuousWithinAt (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hb)]
  dsimp [f]
  rw [add_zero]
  have hnon : 0 ≤ (x + b) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
  linarith

private lemma norm_line_power_continuous {x : ℝ} (hx : 0 < x) (s : ℝ) :
    Continuous (fun t : ℝ => ‖line x s t‖ ^ (-(3 / 2) : ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn : ‖line x s t‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    intro h; have h' := line_re x s t; rw [h, Complex.zero_re] at h'; linarith)
  have hc : Continuous (fun t : ℝ => ‖line x s t‖) := by unfold line; fun_prop
  exact (Real.continuousAt_rpow_const _ _ (Or.inl hn)).comp_of_eq
    (hc.continuousAt (x := t)) rfl

private lemma norm_line_integral {x r s : ℝ} (hx : 0 < x) (hs : s ∈ Icc 0 r) :
    (∫ t in 0..r, ‖line x s t‖ ^ (-(3 / 2) : ℝ)) ≤
      (4 * (2 : ℝ) ^ (3 / 2 : ℝ)) * x ^ (-(1 / 2) : ℝ) := by
  let f (t : ℝ) := (x + |t - s|) ^ (-(3 / 2) : ℝ)
  let K := (2 : ℝ) ^ (3 / 2 : ℝ)
  have hC := norm_line_power_continuous hx s
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht : x + |t - s| ≠ 0 := by linarith [abs_nonneg (t - s)]
    have hc : Continuous (fun t : ℝ => x + |t - s|) := by fun_prop
    exact (Real.continuousAt_rpow_const _ _ (Or.inl ht)).comp_of_eq
      (hc.continuousAt (x := t)) rfl
  have hle (t : ℝ) : ‖line x s t‖ ^ (-(3 / 2) : ℝ) ≤ K * f t := by
    have h₁ := Complex.abs_re_le_norm (line x s t)
    have h₂ := Complex.abs_im_le_norm (line x s t)
    rw [line_re, abs_neg, abs_of_pos hx] at h₁
    rw [line_im] at h₂
    have ht : 0 < x + |t - s| := by linarith [abs_nonneg (t - s)]
    have hb : (x + |t - s|) / 2 ≤ ‖line x s t‖ := by linarith
    have H := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (x + |t - s|) / 2) hb
      (by norm_num : (-(3 / 2) : ℝ) ≤ 0)
    refine H.trans_eq ?_
    rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  have hr : 0 ≤ r := hs.1.trans hs.2
  have hsplit : (∫ t in 0..r, f t) = (∫ t in 0..s, (x + t) ^ (-(3 / 2) : ℝ)) +
      ∫ t in 0..(r - s), (x + t) ^ (-(3 / 2) : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s r)]
    apply congrArg₂ (· + ·)
    · calc
        _ = ∫ t in 0..s, (x + (s - t)) ^ (-(3 / 2) : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hs.1] at ht
          unfold f
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_left (f := fun t => (x + t) ^ (-(3 / 2) : ℝ)) s]
          simp
    · calc
        _ = ∫ t in s..r, (x + (t - s)) ^ (-(3 / 2) : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hs.2] at ht
          unfold f
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_right (f := fun t => (x + t) ^ (-(3 / 2) : ℝ)) s]
          simp
  calc
    _ ≤ ∫ t in 0..r, K * f t := intervalIntegral.integral_mono_on hr
      (hC.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _)
      (fun t _ => hle t)
    _ = K * ((∫ t in 0..s, (x + t) ^ (-(3 / 2) : ℝ)) +
        ∫ t in 0..(r - s), (x + t) ^ (-(3 / 2) : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, hsplit]
    _ ≤ K * (2 * x ^ (-(1 / 2) : ℝ) + 2 * x ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (shifted_power_integral hx hs.1) (shifted_power_integral hx (sub_nonneg.mpr hs.2)))
        (by dsimp [K]; positivity)
    _ = _ := by dsimp [K]; ring

private def windowed (F : ℂ → ℂ) (r x s : ℝ) (t : ℂ) : ℂ :=
  bump r t * F (line x s t)

private lemma analytic_windowed {F : ℂ → ℂ} {r x s : ℝ} {t : ℂ}
    (h : AnalyticAt ℂ F (line x s t)) : AnalyticAt ℂ (windowed F r x s) t := by
  have hline : AnalyticAt ℂ (line x s) t := by unfold line; fun_prop
  exact (bump_analytic r t).mul (h.comp hline)

private lemma windowed_endpoint {F : ℂ → ℂ} {r x s : ℝ} {k : ℕ} (hk : k < 4)
    {t : ℂ} (ht : t = 0 ∨ t = (r : ℂ)) (h : AnalyticAt ℂ F (line x s t)) :
    iteratedDeriv k (windowed F r x s) t = 0 := by
  have hline : AnalyticAt ℂ (line x s) t := by unfold line; fun_prop
  change iteratedDeriv k (bump r * (F ∘ line x s)) t = 0
  rw [iteratedDeriv_mul (bump_analytic r t).contDiffAt (h.comp hline).contDiffAt]
  apply Finset.sum_eq_zero
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he : iteratedDeriv i (bump r) t = 0 := by
    rcases ht with rfl | rfl
    · exact (iteratedDeriv_bump_zero r (hik.trans_lt hk)).1
    · exact (iteratedDeriv_bump_zero r (hik.trans_lt hk)).2
  simp [he]

private lemma windowed_osc_bound {F : ℂ → ℂ} {r x s v C M : ℝ}
    (hx : 0 < x) (hs : s ∈ Icc 0 r)
    (hF : ∀ t ∈ Icc 0 r, AnalyticAt ℂ F (line x s t) ∧
      ∀ k ≤ 4, ‖iteratedDeriv k F (line x s t)‖ ≤ C * ‖line x s t‖ ^ (-(3 / 2) : ℝ))
    (hM : 0 < M) (hC : 0 < C)
    (hB : ∀ k ≤ 4, ∀ t ∈ Icc 0 r, ‖iteratedDeriv k (bump r) (t : ℂ)‖ ≤ M) :
    |v| ^ 4 * ‖oscillatory r v (fun t : ℝ => windowed F r x s t)‖ ≤
      (16 * M * C * (4 * (2 : ℝ) ^ (3 / 2 : ℝ))) * x ^ (-(1 / 2) : ℝ) := by
  let f (t : ℝ) := windowed F r x s (t : ℂ)
  have hr : 0 ≤ r := hs.1.trans hs.2
  have ha (t : ℝ) (ht : t ∈ Icc 0 r) : AnalyticAt ℝ f t :=
    analytic_real_comp (analytic_windowed (hF t ht).1)
  have hzero (k : ℕ) (hk : k < 4) : iteratedDeriv k f 0 = 0 ∧ iteratedDeriv k f r = 0 := by
    have h0 := (hF 0 ⟨le_rfl, hr⟩).1
    have hR := (hF r ⟨hr, le_rfl⟩).1
    constructor
    · rw [iteratedDeriv_on_real (analytic_windowed h0), Complex.ofReal_zero]
      exact windowed_endpoint hk (Or.inl rfl) (by simpa using h0)
    · rw [iteratedDeriv_on_real (analytic_windowed hR)]
      exact windowed_endpoint hk (Or.inr rfl) hR
  rw [oscillatory_four hr ha hzero]
  have hbound (t : ℝ) (ht : t ∈ Icc 0 r) :
      ‖iteratedDeriv 4 f t‖ ≤ (16 * M * C) * ‖line x s t‖ ^ (-(3 / 2) : ℝ) := by
    have h := (hF t ht).1
    have hline : AnalyticAt ℂ (line x s) (t : ℂ) := by unfold line; fun_prop
    rw [iteratedDeriv_on_real (analytic_windowed h)]
    change ‖iteratedDeriv 4 (bump r * (F ∘ line x s)) (t : ℂ)‖ ≤ _
    rw [iteratedDeriv_mul (bump_analytic r (t : ℂ)).contDiffAt (h.comp hline).contDiffAt]
    have hb (i : ℕ) (hi : i ≤ 4) :
        ‖iteratedDeriv i (F ∘ line x s) (t : ℂ)‖ ≤ C * ‖line x s t‖ ^ (-(3 / 2) : ℝ) := by
      change ‖iteratedDeriv i (fun w => F (line x s w)) (t : ℂ)‖ ≤ _
      rw [iteratedDeriv_line h, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact (hF t ht).2 i hi
    have he := weighted_sum_bound 4 _ _ (fun i hi => hB i hi t ht) hb
    convert he using 1
    ring
  have hcont : ContinuousOn (iteratedDeriv 4 f) (Icc 0 r) :=
    fun t ht => (analytic_iterated (ha t ht) 4).continuousAt.continuousWithinAt
  have hnorm := (norm_line_power_continuous hx s).continuousOn (s := Icc 0 r)
  unfold oscillatory
  calc
    _ ≤ ∫ t in 0..r, ‖iteratedDeriv 4 f t * wave v t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ t in 0..r, (16 * M * C) * ‖line x s t‖ ^ (-(3 / 2) : ℝ) := by
      apply intervalIntegral.integral_mono_on hr
        ((hcont.mul (wave_continuous v).continuousOn).norm.intervalIntegrable_of_Icc hr)
        ((continuousOn_const.mul hnorm).intervalIntegrable_of_Icc hr)
      intro t ht
      simpa only [Pi.mul_apply, norm_mul, norm_wave, mul_one] using hbound t ht
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (norm_line_integral hx hs)
        (show 0 ≤ 16 * M * C by positivity)

private def window (r v : ℝ) : ℂ := oscillatory r v (fun t : ℝ => bump r t)

private lemma norm_window {r M : ℝ} (hr : 0 ≤ r)
    (hM : ∀ t ∈ Icc 0 r, ‖bump r (t : ℂ)‖ ≤ M) (v : ℝ) :
    ‖window r v‖ ≤ M * r := by
  unfold window oscillatory
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => bump r (t : ℂ) * wave v t) (a := 0) (b := r) (C := M)
    (fun t ht => by
      rw [norm_mul, norm_wave, mul_one]
      rw [uIoc_of_le hr] at ht
      exact hM t (Ioc_subset_Icc_self ht))
  simpa [abs_of_nonneg hr] using h

private lemma wave_add (u v t : ℝ) : wave (u + v) t = wave u t * wave v t := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

open scoped ComplexConjugate in
private lemma window_neg (r v : ℝ) : window r (-v) = conj (window r v) := by
  unfold window oscillatory
  rw [← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro t _
  change bump r (t : ℂ) * wave (-v) t = conj (bump r (t : ℂ) * wave v t)
  rw [map_mul, bump_ofReal, Complex.conj_ofReal, ← bump_ofReal]
  congr 1
  unfold wave
  rw [← Complex.exp_conj]
  simp

private lemma window_zero_pos {r : ℝ} (hr : 0 < r) : 0 < Complex.normSq (window r 0) := by
  have hw : 0 < ∫ t in 0..r, weight r t := by
    apply intervalIntegral.integral_pos hr
    · unfold weight; fun_prop
    · intro t _; unfold weight; positivity
    · refine ⟨r / 2, ⟨by linarith, by linarith⟩, ?_⟩
      unfold weight
      have : 0 < r - r / 2 := by linarith
      positivity
  rw [window, oscillatory]
  simp only [wave, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, bump_ofReal,
    intervalIntegral.integral_ofReal, Complex.normSq_ofReal]
  positivity

private lemma integrate_hasSum {r : ℝ} (hr : 0 ≤ r) {u : ℕ → ℝ → ℂ}
    {f : ℝ → ℂ} {b : ℕ → ℝ} (hb : Summable b) (hu : ∀ m, Continuous (u m))
    (hbound : ∀ m t, t ∈ Icc 0 r → ‖u m t‖ ≤ b m)
    (hf : ∀ t ∈ Icc 0 r, HasSum (fun m => u m t) (f t)) :
    HasSum (fun m => ∫ t in 0..r, u m t) (∫ t in 0..r, f t) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => b m)
    (fun m => (hu m).aestronglyMeasurable)
  · intro m
    filter_upwards with t ht
    rw [uIoc_of_le hr] at ht
    exact hbound m t (Ioc_subset_Icc_self ht)
  · exact Eventually.of_forall fun _ _ => hb
  · exact intervalIntegrable_const
  · filter_upwards with t ht
    rw [uIoc_of_le hr] at ht
    exact hf t (Ioc_subset_Icc_self ht)

private lemma hasSum_congr_terms {f g : ℕ → ℂ} {z : ℂ}
    (h : HasSum f z) (he : ∀ m, f m = g m) : HasSum g z := by
  rwa [← funext he]

private def localFourier (F : ℂ → ℂ) (r x : ℝ) (n : ℕ) : ℂ :=
  ∫ s in 0..r, oscillatory r (-(n : ℝ)) (fun t : ℝ => windowed F r x s t) *
    (bump r (s : ℂ) * wave n s)

private lemma cmoment_wave {a : ℕ → ℝ} (x s t : ℝ) (m n : ℕ) :
    cmoment a 0 (line x s t) m * wave (-(n : ℝ)) t =
      (moment a 0 (-x) m : ℂ) * wave ((m : ℝ) - n) t * wave (-(m : ℝ)) s := by
  simp only [cmoment, moment, wave, line, pow_zero, mul_one, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_neg]
  simp only [mul_assoc, ← Complex.exp_add]
  ring_nf

open scoped ComplexConjugate in
/-- The two integrations attach the squared norm of the Fourier transform
of the weight to each damped coefficient. -/
private lemma hasSum_localFourier {a : ℕ → ℝ} {F : ℂ → ℂ} (ha : ∀ m, 0 ≤ a m)
    (hF : ∀ z ∈ left, HasSum (cmoment a 0 z) (F z))
    {r x M : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hM : 0 < M)
    (hB : ∀ t ∈ Icc 0 r, ‖bump r (t : ℂ)‖ ≤ M) (n : ℕ) :
    HasSum (fun m => ((moment a 0 (-x) m *
      Complex.normSq (window r ((m : ℝ) - n)) : ℝ) : ℂ)) (localFourier F r x n) := by
  let d := moment a 0 (-x)
  have hd (m : ℕ) : 0 ≤ d m := by have := ha m; unfold d moment; positivity
  have hds := summable_moment ha hF 0 (neg_neg_of_pos hx)
  have hb : Continuous (fun t : ℝ => bump r (t : ℂ)) := by unfold bump; fun_prop
  have hinner (s : ℝ) :
      HasSum (fun m : ℕ => (d m : ℂ) * window r ((m : ℝ) - n) * wave (-(m : ℝ)) s)
        (oscillatory r (-(n : ℝ)) (fun t : ℝ => windowed F r x s t)) := by
    let u (m : ℕ) (t : ℝ) :=
      (d m : ℂ) * (bump r (t : ℂ) * wave ((m : ℝ) - n) t) * wave (-(m : ℝ)) s
    have hu (m : ℕ) : Continuous (u m) :=
      (continuous_const.mul (hb.mul (wave_continuous _))).mul continuous_const
    have hf (t : ℝ) (_ : t ∈ Icc 0 r) : HasSum (fun m => u m t)
        (windowed F r x s t * wave (-(n : ℝ)) t) := by
      rw [windowed, mul_assoc]
      refine hasSum_congr_terms (((hF _ (line_left hx s t)).mul_right
        (wave (-(n : ℝ)) t)).mul_left (bump r (t : ℂ))) ?_
      intro m
      dsimp [u, d]
      rw [cmoment_wave x s t m n]
      ring
    have hs := integrate_hasSum hr (hds.mul_right M) hu (fun m t ht => ?_) hf
    · unfold oscillatory
      refine hasSum_congr_terms hs fun m => ?_
      unfold u window oscillatory
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    · dsimp [u]
      simp only [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd m)]
      exact mul_le_mul_of_nonneg_left (hB t ht) (hd m)
  let u (m : ℕ) (s : ℝ) :=
    ((d m : ℂ) * window r ((m : ℝ) - n)) * (bump r (s : ℂ) * wave ((n : ℝ) - m) s)
  have hu (m : ℕ) : Continuous (u m) := continuous_const.mul (hb.mul (wave_continuous _))
  have houter (s : ℝ) (_ : s ∈ Icc 0 r) :
      HasSum (fun m => u m s)
        (oscillatory r (-(n : ℝ)) (fun t : ℝ => windowed F r x s t) *
          (bump r (s : ℂ) * wave n s)) := by
    refine hasSum_congr_terms ((hinner s).mul_right _) fun m => ?_
    dsimp [u]
    rw [show (n : ℝ) - m = -(m : ℝ) + n by ring, wave_add]
    ring
  have hs := integrate_hasSum hr (hds.mul_right ((M * r) * M)) hu (fun m s hs => ?_) houter
  · unfold localFourier
    refine hasSum_congr_terms hs fun m => ?_
    unfold u
    rw [intervalIntegral.integral_const_mul]
    change (d m : ℂ) * window r ((m : ℝ) - n) * window r ((n : ℝ) - m) = _
    rw [show (n : ℝ) - m = -((m : ℝ) - n) by ring, window_neg, mul_assoc, Complex.mul_conj,
      Complex.ofReal_mul]
  · dsimp [u]
    simp only [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd m)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_window hr hB _) (hB s hs) (norm_nonneg _) (by positivity)) (hd m)

private lemma localFourier_lower {a : ℕ → ℝ} {F : ℂ → ℂ} (ha : ∀ m, 0 ≤ a m)
    (hF : ∀ z ∈ left, HasSum (cmoment a 0 z) (F z))
    {r x M : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hM : 0 < M)
    (hB : ∀ t ∈ Icc 0 r, ‖bump r (t : ℂ)‖ ≤ M) (n : ℕ) :
    moment a 0 (-x) n * Complex.normSq (window r 0) ≤ ‖localFourier F r x n‖ := by
  have hs := (Complex.reCLM.hasSum (hasSum_localFourier ha hF hr hx hM hB n))
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hs
  have hle := hs.summable.le_tsum n (fun m _ => by
    exact mul_nonneg (by have := ha m; unfold moment; positivity) (Complex.normSq_nonneg _))
  rw [hs.tsum_eq, sub_self] at hle
  exact hle.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private lemma localFourier_upper {F : ℂ → ℂ} {r x C M : ℝ} (hr : 0 < r)
    (hx : 0 < x)
    (hF : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 r, AnalyticAt ℂ F (line x s t) ∧
      ∀ k ≤ 4, ‖iteratedDeriv k F (line x s t)‖ ≤ C * ‖line x s t‖ ^ (-(3 / 2) : ℝ))
    (hM : 0 < M) (hC : 0 < C)
    (hB : ∀ k ≤ 4, ∀ t ∈ Icc 0 r, ‖iteratedDeriv k (bump r) (t : ℂ)‖ ≤ M)
    (n : ℕ) :
    (n : ℝ) ^ 4 * ‖localFourier F r x n‖ ≤
      ((16 * M * C * (4 * (2 : ℝ) ^ (3 / 2 : ℝ))) * M * r) * x ^ (-(1 / 2) : ℝ) := by
  let f (s : ℝ) := oscillatory r (-(n : ℝ)) (fun t : ℝ => windowed F r x s t)
  let K := 16 * M * C * (4 * (2 : ℝ) ^ (3 / 2 : ℝ))
  have hnorm (s : ℝ) (hs : s ∈ Ioc 0 r) :
      ‖(n : ℂ) ^ 4 * (f s * (bump r (s : ℂ) * wave n s))‖ ≤
        (K * x ^ (-(1 / 2) : ℝ)) * M := by
    have hs' := Ioc_subset_Icc_self hs
    have hi := windowed_osc_bound (v := -(n : ℝ)) hx hs' (hF s hs') hM hC hB
    have hbr : ‖bump r (s : ℂ)‖ ≤ M := by
      simpa only [iteratedDeriv_zero] using hB 0 (Nat.zero_le _) s hs'
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_mul, norm_wave, mul_one, ← mul_assoc]
    apply mul_le_mul ?_ hbr (norm_nonneg _) (by dsimp [K]; positivity)
    simpa [f, K, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hi
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := r)
    (f := fun s : ℝ => (n : ℂ) ^ 4 * (f s * (bump r (s : ℂ) * wave n s)))
    (C := (K * x ^ (-(1 / 2) : ℝ)) * M)
    (fun s hs => hnorm s (by simpa only [uIoc_of_le hr.le] using hs))
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_pow, Complex.norm_natCast] at h
  simp only [sub_zero, abs_of_pos hr] at h
  change (n : ℝ) ^ 4 * ‖∫ s in 0..r, f s * (bump r (s : ℂ) * wave n s)‖ ≤
    (K * M * r) * x ^ (-(1 / 2) : ℝ)
  exact h.trans_eq (by ring)

private lemma scaled_eventually_le {a : ℕ → ℝ} {F P B : ℂ → ℂ} (ha : ∀ m, 0 ≤ a m)
    (hF : ∀ z ∈ left, HasSum (cmoment a 0 z) (F z))
    (hp : AnalyticAt ℂ P 0) (hb : AnalyticAt ℂ B 0)
    (he : ∀ᶠ z in 𝓝[left] 0, F z = P z + branch z * B z) :
    ∃ D : ℝ, ∀ᶠ n in atTop, scaled a n ≤ D := by
  obtain ⟨ρ, C, hρ, hC, hloc⟩ := exists_local_deriv_bound hp hb he
  let r := ρ / 3
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨M, hM, hB⟩ := exists_bump_bound r
  let K := (16 * M * C * (4 * (2 : ℝ) ^ (3 / 2 : ℝ))) * M * r
  let W := Complex.normSq (window r 0)
  have hW : 0 < W := window_zero_pos hr
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨K / (Real.exp (-1) * W), ?_⟩
  have hsv : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ < r := ht.eventually (Iio_mem_nhds hr)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hsv] with n hn hnr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x := (n : ℝ)⁻¹
  have hx : 0 < x := inv_pos.mpr hnR
  have hlocal (s : ℝ) (hs : s ∈ Icc 0 r) (t : ℝ) (ht' : t ∈ Icc 0 r) :
      AnalyticAt ℂ F (line x s t) ∧
      ∀ k ≤ 4, ‖iteratedDeriv k F (line x s t)‖ ≤ C * ‖line x s t‖ ^ (-(3 / 2) : ℝ) :=
    hloc _ ((line_norm_le hx hs ht').trans_lt (by dsimp [r] at hnr ⊢; dsimp [x]; linarith))
      (line_left hx s t)
  have hu := localFourier_upper hr hx hlocal hM hC hB n
  have hl := localFourier_lower ha hF hr.le hx hM
    (fun s hs => by simpa only [iteratedDeriv_zero] using hB 0 (Nat.zero_le _) s hs) n
  have hex : (n : ℝ) * -x = -1 := by dsimp [x]; rw [mul_neg, mul_inv_cancel₀ hnR.ne']
  simp only [moment, pow_zero, mul_one, hex] at hl
  have hpow : x ^ (-(1 / 2) : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    simp [x]
  have hpow' : (n : ℝ) ^ (4 : ℕ) = (n : ℝ) ^ (7 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hnR, ← Real.rpow_natCast]
    congr 1; norm_num
  have hh := (mul_le_mul_of_nonneg_left hl (show 0 ≤ (n : ℝ) ^ (4 : ℕ) by positivity)).trans hu
  rw [hpow, hpow'] at hh
  have hh' : (scaled a n * (Real.exp (-1) * W)) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
      K * (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ = ((n : ℝ) ^ (7 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) *
          (a n * Real.exp (-1) * Complex.normSq (window r 0)) := by
        unfold scaled W
        ring
      _ ≤ _ := hh
  exact (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hnR _)).mp hh')

end OMA.P_mo_234526

open OMA.P_mo_234526 in
theorem OMA.solution : type_of% @OMA.S_mo_234526.main := by
  intro a ha0 hap _ F P B hF hp hb hB0 he
  change 0 < limsup (fun n => ENNReal.ofReal (scaled a n)) atTop ∧
    limsup (fun n => ENNReal.ofReal (scaled a n)) atTop < ⊤
  have ha (m : ℕ) : 0 ≤ a m := by
    rcases m with _ | m
    · simp [ha0]
    · exact (hap _ (Nat.succ_pos _)).le
  have hsum (z : ℂ) (hz : z ∈ left) : HasSum (cmoment a 0 z) (F z) := by
    change HasSum (fun m : ℕ => (a m : ℂ) * (m : ℂ) ^ (0 : ℕ) * Complex.exp (m * z)) (F z)
    simpa only [pow_zero, mul_one] using hF z hz
  have hex : ∀ᶠ z in 𝓝[left] 0, F z = P z + branch z * B z := he
  constructor
  · by_contra! h
    have hzero := le_antisymm h bot_le
    have hlim := normalized_deriv_limit hp hb hex
    have hlim0 := normalized_series_zero ha hsum hzero
    have hcoeff : coefficient 4 ≠ 0 := by norm_num [coefficient]
    have hpos := norm_pos_iff.mpr (mul_ne_zero hcoeff hB0)
    have heq := tendsto_nhds_unique hlim.norm hlim0
    exact hpos.ne' heq
  · obtain ⟨D, hD⟩ := scaled_eventually_le ha hsum hp hb hex
    exact (limsup_le_of_le isCobounded_le_of_bot
      (hD.mono fun _ hn => ENNReal.ofReal_le_ofReal hn)).trans_lt ENNReal.ofReal_lt_top
