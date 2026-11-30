import OMAStatements.S_mo_302389
import Mathlib

namespace P302389

open OMA.S_mo_302389 MeasureTheory Complex

lemma slice (R r t : ℝ) (hr : 0 < r) (hR : r < R) (C : Set ℂ) (hC : Convex ℝ C)
    (hCT : ∀ w ∈ C, (‖w‖ - R) ^ 2 + t ^ 2 ≤ r ^ 2) :
    volume C ≤ volume {w : ℂ | (‖w‖ - R) ^ 2 + t ^ 2 ≤ r ^ 2 ∧ (w.re - R) ^ 2 + t ^ 2 ≤ r ^ 2} := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c0, hc0⟩
  · simp
  have ht : t ^ 2 ≤ r ^ 2 := by nlinarith [hCT c0 hc0, sq_nonneg (‖c0‖ - R)]
  set s := Real.sqrt (r ^ 2 - t ^ 2) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = r ^ 2 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hsr : s ≤ r := by nlinarith [sq_nonneg t]
  have hdisj : Disjoint (Metric.ball (0 : ℂ) (R - s)) C := by
    rw [Set.disjoint_left]
    intro w hwD hwC
    rw [mem_ball_zero_iff] at hwD
    have := hCT w hwC
    nlinarith [norm_nonneg w]
  obtain ⟨f, u, hfD, hfC⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball hC hdisj
  let ζ : ℂ := (f 1 : ℂ) + (f I : ℂ) * I
  have hf : ∀ w : ℂ, f w = (w * (starRingEnd ℂ) ζ).re := by
    intro w
    have e : w = w.re • (1 : ℂ) + w.im • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul]
    simp [ζ, smul_eq_mul]
  have h0D : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (R - s) := Metric.mem_ball_self (by linarith)
  have hζ : ζ ≠ 0 := by
    intro hz
    have a1 := hfD 0 h0D
    have a2 := hfC c0 hc0
    rw [hf, hz] at a2
    rw [map_zero] at a1
    simp at a2
    linarith
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  -- every point of C has large projection on the direction ζ
  have key : ∀ b ∈ C, (R - s) * ‖ζ‖ ≤ f b := by
    intro b hb
    by_contra hlt
    push Not at hlt
    have hfbz : f b / ‖ζ‖ < R - s := by rw [div_lt_iff₀ hn]; linarith
    set l := max ((f b / ‖ζ‖ + (R - s)) / 2) 0 with hl
    have hl0 : 0 ≤ l := le_max_right _ _
    have hlR : l < R - s := by
      rcases le_total ((f b / ‖ζ‖ + (R - s)) / 2) 0 with h | h
      · rw [hl, max_eq_right h]; linarith
      · rw [hl, max_eq_left h]
        linarith
    have hlb : f b ≤ l * ‖ζ‖ := by
      have : f b / ‖ζ‖ ≤ l := le_trans (by linarith) (le_max_left _ _)
      rwa [div_le_iff₀ hn] at this
    let w : ℂ := ((l / ‖ζ‖ : ℝ) : ℂ) * ζ
    have hwD : w ∈ Metric.ball (0 : ℂ) (R - s) := by
      rw [mem_ball_zero_iff]
      simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg hl0 hn.le), div_mul_cancel₀ _ hn.ne']
      exact hlR
    have hfw : f w = l * ‖ζ‖ := by
      rw [hf]
      simp only [w]
      rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul]
      rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      field_simp
    have := hfD w hwD
    have := hfC b hb
    linarith
  let c : ℂ := (starRingEnd ℂ) ζ * ((‖ζ‖⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos hn]
    field_simp
  let a : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  let ψ := _root_.rotation a
  have hψ : ∀ w, ψ w = c * w := fun w => rfl
  have hT : MeasurableSet {w : ℂ | (‖w‖ - R) ^ 2 + t ^ 2 ≤ r ^ 2 ∧ (w.re - R) ^ 2 + t ^ 2 ≤ r ^ 2} := by
    apply IsClosed.measurableSet
    apply IsClosed.inter
    · exact isClosed_le (f := fun w : ℂ => (‖w‖ - R) ^ 2 + t ^ 2) (by fun_prop) continuous_const
    · exact isClosed_le (f := fun w : ℂ => (w.re - R) ^ 2 + t ^ 2) (by fun_prop) continuous_const
  have hsub : C ⊆ ψ ⁻¹' {w : ℂ | (‖w‖ - R) ^ 2 + t ^ 2 ≤ r ^ 2 ∧ (w.re - R) ^ 2 + t ^ 2 ≤ r ^ 2} := by
    intro b hb
    have hnb : ‖ψ b‖ = ‖b‖ := by rw [hψ, norm_mul, hc, one_mul]
    have hre : (ψ b).re = f b / ‖ζ‖ := by
      rw [hψ, hf]
      simp only [c]
      rw [mul_comm b, mul_assoc, mul_comm _ b, ← mul_assoc]
      rw [Complex.re_mul_ofReal, div_eq_mul_inv]
    have h1 := hCT b hb
    have h2 := key b hb
    have h3 : R - s ≤ (ψ b).re := by rw [hre, le_div_iff₀ hn]; exact h2
    have h4 : (ψ b).re ≤ ‖ψ b‖ := Complex.re_le_norm _
    have h5 : ‖b‖ ≤ R + s := by nlinarith
    refine ⟨by rw [hnb]; exact h1, ?_⟩
    nlinarith
  calc volume C ≤ volume (ψ ⁻¹' {w : ℂ | (‖w‖ - R) ^ 2 + t ^ 2 ≤ r ^ 2 ∧ (w.re - R) ^ 2 + t ^ 2 ≤ r ^ 2}) :=
        measure_mono hsub
    _ = _ := (LinearIsometryEquiv.measurePreserving ψ).measure_preimage hT.nullMeasurableSet

lemma cs2 {a b x y u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ^ 2 + u ^ 2 ≤ r ^ 2) (hy : y ^ 2 + v ^ 2 ≤ r ^ 2) :
    (a * x + b * y) ^ 2 + (a * u + b * v) ^ 2 ≤ r ^ 2 := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (x - y), sq_nonneg (u - v), mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)), mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

lemma body_closed (R r : ℝ) : IsClosed (body R r) := by
  apply IsClosed.inter
  · exact isClosed_le (f := fun p : ℝ × ℂ => (‖p.2‖ - R) ^ 2 + p.1 ^ 2) (by fun_prop) continuous_const
  · exact isClosed_le (f := fun p : ℝ × ℂ => (p.2.re - R) ^ 2 + p.1 ^ 2) (by fun_prop) continuous_const

lemma body_compact (R r : ℝ) (hr : 0 < r) (hR : r < R) : IsCompact (body R r) := by
  apply Metric.isCompact_of_isClosed_isBounded (body_closed R r)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R + r, fun p hp => ?_⟩
  obtain ⟨h1, _⟩ := hp
  simp only [torus, Set.mem_ofPred_eq] at h1
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (‖p.2‖ - R), norm_nonneg p.2]
  · nlinarith [sq_nonneg (‖p.2‖ - R), sq_nonneg p.1, norm_nonneg p.2]

lemma body_convex (R r : ℝ) : Convex ℝ (body R r) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  simp only [torus, Set.mem_ofPred_eq] at hp1 hq1 hp2 hq2
  have e1 : (a • p + b • q).1 = a * p.1 + b * q.1 := by simp
  have e2 : (a • p + b • q).2 = a • p.2 + b • q.2 := by simp
  have ere : (a • p.2 + b • q.2).re - R = a * (p.2.re - R) + b * (q.2.re - R) := by
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    have : R = (a + b) * R := by rw [hab, one_mul]
    linarith
  have enorm : ‖a • p.2 + b • q.2‖ - R ≤ a * (‖p.2‖ - R) + b * (‖q.2‖ - R) := by
    have := norm_add_le (a • p.2) (b • q.2)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb] at this
    have : R = (a + b) * R := by rw [hab, one_mul]
    nlinarith
  have hrn : (a • p.2 + b • q.2).re ≤ ‖a • p.2 + b • q.2‖ := Complex.re_le_norm _
  have hcyl := cs2 ha hb hab hp2 hq2
  have hcyl' : ((a • p.2 + b • q.2).re - R) ^ 2 + (a * p.1 + b * q.1) ^ 2 ≤ r ^ 2 := by
    rw [ere]; exact hcyl
  refine ⟨?_, ?_⟩
  · simp only [torus, Set.mem_ofPred_eq, e1, e2]
    have hm := cs2 ha hb hab hp1 hq1
    rcases le_or_gt 0 (‖a • p.2 + b • q.2‖ - R) with h | h
    · nlinarith
    · nlinarith
  · simp only [Set.mem_ofPred_eq, e1, e2]
    exact hcyl'

lemma body_interior (R r : ℝ) (hr : 0 < r) (hR : r < R) : (interior (body R r)).Nonempty := by
  let O : Set (ℝ × ℂ) := {p | (‖p.2‖ - R) ^ 2 + p.1 ^ 2 < r ^ 2} ∩ {p | (p.2.re - R) ^ 2 + p.1 ^ 2 < r ^ 2}
  have hO : IsOpen O := by
    apply IsOpen.inter
    · exact isOpen_lt (f := fun p : ℝ × ℂ => (‖p.2‖ - R) ^ 2 + p.1 ^ 2) (by fun_prop) continuous_const
    · exact isOpen_lt (f := fun p : ℝ × ℂ => (p.2.re - R) ^ 2 + p.1 ^ 2) (by fun_prop) continuous_const
  have hsub : O ⊆ body R r := by
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    simp only [Set.mem_ofPred_eq] at h1 h2
    refine ⟨?_, ?_⟩
    · simp only [torus, Set.mem_ofPred_eq]; exact le_of_lt h1
    · simp only [Set.mem_ofPred_eq]; exact le_of_lt h2
  have hmem : ((0 : ℝ), ((R : ℝ) : ℂ)) ∈ O := by
    have hR0 : 0 ≤ R := by linarith
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0]
      nlinarith
    · simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
      nlinarith
  exact ⟨_, interior_maximal hsub hO hmem⟩

end P302389

open P302389 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_302389.main := by
  intro R r hr hR
  refine ⟨body_compact R r hr hR, body_convex R r, body_interior R r hr hR, ?_⟩
  intro B hBc hBconv _ hBT
  rw [Measure.volume_eq_prod, Measure.prod_apply hBc.isClosed.measurableSet,
    Measure.prod_apply (body_closed R r).measurableSet]
  apply lintegral_mono
  intro t
  apply slice R r t hr hR (Prod.mk t ⁻¹' B)
  · intro x hx y hy a b ha hb hab
    have e : ((t, a • x + b • y) : ℝ × ℂ) = a • (t, x) + b • (t, y) := by
      ext <;> simp [← add_mul, hab]
    show (t, a • x + b • y) ∈ B
    rw [e]
    exact hBconv hx hy ha hb hab
  · intro w hw
    exact hBT hw
