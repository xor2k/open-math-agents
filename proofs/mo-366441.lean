import OMAStatements.S_mo_366441
import Mathlib
open MeasureTheory Filter Topology
namespace H366
noncomputable section
abbrev μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
abbrev S (u : ℝ) : Set ℝ := Metric.closedBall (Int.fract (1 / u)) u
def F (p : ENNReal) [Fact (1 ≤ p)] (u : ℝ) : Lp ℝ p μ :=
  indicatorConstLp p (s := S u) measurableSet_closedBall (measure_ne_top μ _) u

lemma mu_le (u : ℝ) : μ.real (S u) ≤ 2 * |u| := by
  have h1 : μ (S u) ≤ volume (Metric.closedBall (Int.fract (1 / u)) |u|) :=
    (Measure.restrict_le_self _).trans (measure_mono (Metric.closedBall_subset_closedBall (le_abs_self u)))
  rw [Real.volume_closedBall] at h1
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  exact this

lemma deriv0 (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasFDerivAt (F p) (0 : ℝ →L[ℝ] Lp ℝ p μ) 0 := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by have := (Fact.out : 1 ≤ p); positivity) hp
  have hF0 : F p 0 = 0 := by
    rw [← norm_eq_zero]
    have hn : ‖F p 0‖ = ‖(0:ℝ)‖ * μ.real (S 0) ^ (1 / p.toReal) :=
      norm_indicatorConstLp (by have := (Fact.out : 1 ≤ p); positivity) hp
    simp [hn]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, hF0, sub_zero, zero_apply]
  have ht : Tendsto (fun u : ℝ => (2 * |u|) ^ (1 / p.toReal)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => (2 * |u|) ^ (1 / p.toReal)) 0 :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).comp (by fun_prop)
    have h0 : (2 * |(0:ℝ)|) ^ (1 / p.toReal) = 0 := by
      simp only [abs_zero, mul_zero]; exact Real.zero_rpow (by positivity)
    have := hc.tendsto
    rwa [h0] at this
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [ht.eventually (ge_mem_nhds hc)] with u hu
  have hn : ‖F p u‖ = ‖u‖ * μ.real (S u) ^ (1 / p.toReal) :=
    norm_indicatorConstLp (by have := (Fact.out : 1 ≤ p); positivity) hp
  rw [hn, mul_comm c]
  gcongr
  exact (Real.rpow_le_rpow measureReal_nonneg (mu_le u) (by positivity)).trans hu
lemma key (d ε : ℝ) (hε : 0 < ε) (ω : ℝ) (hω : ω ∈ Set.Ico (0:ℝ) 1) (φ : ℝ → ℝ)
    (h : ∀ q : ℚ, φ q = (S q).indicator (fun _ => (q:ℝ)) ω)
    (hb : ∀ y : ℝ, dist y 0 < ε → ‖φ (0 + y) - φ 0 - y • d‖ ≤ 1/4 * ‖y‖) : False := by
  have h0 : φ 0 = 0 := by simpa using h 0
  -- negative side
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show -ε < 0 by linarith)
  have hS : S q1 = ∅ := Metric.closedBall_eq_empty.mpr hq1b
  have e1 : φ q1 = 0 := by rw [h q1, hS]; simp
  have b1 := hb q1 (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  rw [zero_add, e1, h0] at b1
  simp only [sub_zero, zero_sub, norm_neg, smul_eq_mul, norm_mul, Real.norm_eq_abs] at b1
  have hd1 : |d| ≤ 1/4 := by
    have : 0 < |(q1:ℝ)| := abs_pos.mpr hq1b.ne
    nlinarith
  -- positive side
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn1 : (1:ℝ) ≤ n + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ω < min 1 (ω + 1 / (n + 1 + 1)) by
    simp only [lt_min_iff]; constructor
    · exact hω.2
    · have : (0:ℝ) < 1 / (n + 1 + 1) := by positivity
      linarith)
  simp only [lt_min_iff] at hr2
  set m : ℝ := n + 1 with hm
  have hr0 : (0:ℝ) ≤ r := hω.1.trans hr1.le
  have hq : (((1 / (m + r) : ℝ)) : ℝ) = ((1 / ((n + 1 : ℚ) + r) : ℚ) : ℝ) := by push_cast; rfl
  set q : ℚ := 1 / ((n + 1 : ℚ) + r)
  have hqpos : (0:ℝ) < q := by rw [← hq]; positivity
  have hfr : Int.fract (1 / (q:ℝ)) = r := by
    rw [← hq, one_div_one_div, hm, show (n:ℝ) + 1 + r = ((n + 1 : ℕ) : ℝ) + r by push_cast; ring,
      Int.fract_natCast_add, Int.fract_eq_self]
    exact ⟨hr0, hr2.1⟩
  have hmem : ω ∈ S q := by
    rw [Metric.mem_closedBall, hfr, Real.dist_eq, abs_le, ← hq]
    have : 1 / (m + 1) ≤ 1 / (m + r) := one_div_le_one_div_of_le (by positivity) (by linarith [hr2.1])
    constructor <;> linarith
  have e2 : φ q = q := by rw [h q, Set.indicator_of_mem hmem]
  have hqε : (q:ℝ) < ε := by
    rw [← hq]
    have h1 : 1 / (m + r) ≤ 1 / m := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / m < ε := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hn; linarith
    linarith
  have b2 := hb q (by rw [Real.dist_eq, sub_zero, abs_of_pos hqpos]; exact hqε)
  rw [zero_add, e2, h0] at b2
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs] at b2
  rw [show (q:ℝ) - q * d = q * (1 - d) by ring, abs_mul, abs_of_pos hqpos] at b2
  have : |1 - d| ≤ 1/4 := by nlinarith
  rw [abs_le] at this hd1
  linarith [this.1, hd1.2]
end
end H366

open H366 in
theorem OMA.solution : type_of% @OMA.S_mo_366441.main := by
  intro p _ hp
  refine ⟨F p, deriv0 p hp, fun g hg => ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ q : ℚ, g q ω = (S q).indicator (fun _ => (q:ℝ)) ω :=
    ae_all_iff.mpr (fun q => (hg q).trans indicatorConstLp_coeFn)
  filter_upwards [hall, ae_restrict_mem measurableSet_Ico] with ω h hω
  intro hd
  have hD := hd.hasDerivAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hD
  have hB := hD.bound (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hB
  exact key (deriv (fun u => g u ω) 0) ε hε ω hω (fun u => g u ω) h (fun y hy => hb hy)
