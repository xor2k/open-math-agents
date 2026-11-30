import OMAStatements.S_mo_142629
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Proof of the ordered Dirichlet eta series identities and absolute summability
threshold for Re s > 1. We decompose leftTerm and rightTerm into an absolutely
convergent series plus multiples of the alternating Dirichlet eta series,
establish convergence and holomorphy of the paired eta series on Re w > 0 via
an integral bound and Weierstrass's theorem, remove the singularity at w = 1,
identify the paired series with dirichletEta via the identity principle, and
deduce the Re s > 2 absolute summability characterization.
-/

noncomputable section

namespace OMA.P_mo_142629

open Filter
open scoped BigOperators Topology
open OMA.S_mo_142629

private def aTerm (s : ℂ) (n : ℕ) : ℂ :=
  (s - (-1 : ℂ) ^ n) / ((n : ℂ) + 1) ^ s

private def etaTerm (w : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ w

private def pairTerm (k : ℕ) (w : ℂ) : ℂ :=
  1 / ((2 * k + 1 : ℕ) : ℂ) ^ w - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ w

private def etaSeries (w : ℂ) : ℂ :=
  ∑' k : ℕ, pairTerm k w

/-! ### Part A: Elementary decompositions and norm identities -/

private lemma nat_add_one_ne_zero (n : ℕ) : ((n : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (Nat.succ_ne_zero n)

private lemma norm_nat_add_one_cpow (n : ℕ) (w : ℂ) :
    ‖((n : ℂ) + 1) ^ w‖ = ((n : ℝ) + 1) ^ w.re := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]

private lemma summable_rpow_nat_add_one {p : ℝ} :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) ↔ 1 < p := by
  have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) ↔ 1 < p := by
    simp_rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact Real.summable_nat_rpow_inv
  rw [← summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-p)) 1] at h0
  have heq : (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) = (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-p)) := by
    ext n; push_cast; rfl
  rw [heq]
  exact h0

private lemma leftTerm_eq (s : ℂ) (n : ℕ) :
    leftTerm s n = aTerm s n - 2 * etaTerm (s - 1) n := by
  unfold leftTerm aTerm etaTerm
  have hne : ((n : ℂ) + 1) ≠ 0 := nat_add_one_ne_zero n
  have hcpow : ((n : ℂ) + 1) ^ s = ((n : ℂ) + 1) ^ (s - 1) * ((n : ℂ) + 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ hne, Complex.cpow_one]
  have hcpow_ne : ((n : ℂ) + 1) ^ (s - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
  rw [pow_succ, mul_neg_one, hcpow]
  field_simp [hne, hcpow_ne]
  ring

private lemma rightTerm_eq (s : ℂ) (n : ℕ) :
    rightTerm s n = aTerm s n + 2 * etaTerm (s - 1) n := by
  unfold rightTerm aTerm etaTerm
  have hne : ((n : ℂ) + 1) ≠ 0 := nat_add_one_ne_zero n
  have hcpow : ((n : ℂ) + 1) ^ s = ((n : ℂ) + 1) ^ (s - 1) * ((n : ℂ) + 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ hne, Complex.cpow_one]
  have hcpow_ne : ((n : ℂ) + 1) ^ (s - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
  rw [hcpow]
  field_simp [hne, hcpow_ne]
  ring

private lemma summable_norm_aTerm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖aTerm s n‖) := by
  have hbound : ∀ n : ℕ, ‖aTerm s n‖ ≤ (‖s‖ + 1) * ((n : ℝ) + 1) ^ (-s.re) := by
    intro n
    unfold aTerm
    rw [norm_div, norm_nat_add_one_cpow, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc
      ‖s - (-1 : ℂ) ^ n‖ ≤ ‖s‖ + ‖(-1 : ℂ) ^ n‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by simp
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound ?_
  exact (summable_rpow_nat_add_one.mpr hs).mul_left (‖s‖ + 1)

private lemma summable_aTerm {s : ℂ} (hs : 1 < s.re) : Summable (aTerm s) :=
  (summable_norm_aTerm hs).of_norm

private lemma norm_etaTerm (w : ℂ) (n : ℕ) :
    ‖etaTerm w n‖ = ((n : ℝ) + 1) ^ (-w.re) := by
  unfold etaTerm
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_nat_add_one_cpow,
    Real.rpow_neg (by positivity), one_div]

private lemma summable_norm_etaTerm_iff (w : ℂ) :
    Summable (fun n : ℕ => ‖etaTerm w n‖) ↔ 1 < w.re := by
  simp_rw [norm_etaTerm]
  exact summable_rpow_nat_add_one

private lemma summable_norm_leftTerm_iff {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖leftTerm s n‖) ↔ 2 < s.re := by
  have ha := summable_norm_aTerm hs
  have hiff : Summable (fun n : ℕ => ‖etaTerm (s - 1) n‖) ↔ 2 < s.re := by
    rw [summable_norm_etaTerm_iff]
    simp only [Complex.sub_re, Complex.one_re]
    constructor <;> intro h <;> linarith
  rw [← hiff]
  constructor
  · intro hL
    have h2 : Summable (fun n : ℕ => ‖aTerm s n‖ + ‖leftTerm s n‖) := ha.add hL
    have hle : ∀ n : ℕ, ‖etaTerm (s - 1) n‖ ≤ (1 / 2 : ℝ) * (‖aTerm s n‖ + ‖leftTerm s n‖) := by
      intro n
      have heq : 2 * etaTerm (s - 1) n = aTerm s n - leftTerm s n := by
        rw [leftTerm_eq]; ring
      have hn : 2 * ‖etaTerm (s - 1) n‖ = ‖aTerm s n - leftTerm s n‖ := by
        rw [← heq, norm_mul, Complex.norm_ofNat]
      have htri : ‖aTerm s n - leftTerm s n‖ ≤ ‖aTerm s n‖ + ‖leftTerm s n‖ := norm_sub_le _ _
      linarith
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (h2.mul_left (1 / 2))
  · intro heta
    have hle : ∀ n : ℕ, ‖leftTerm s n‖ ≤ ‖aTerm s n‖ + 2 * ‖etaTerm (s - 1) n‖ := by
      intro n
      rw [leftTerm_eq]
      calc
        ‖aTerm s n - 2 * etaTerm (s - 1) n‖
          ≤ ‖aTerm s n‖ + ‖2 * etaTerm (s - 1) n‖ := norm_sub_le _ _
        _ = ‖aTerm s n‖ + 2 * ‖etaTerm (s - 1) n‖ := by rw [norm_mul, Complex.norm_ofNat]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (ha.add (heta.mul_left 2))

private lemma summable_norm_rightTerm_iff {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖rightTerm s n‖) ↔ 2 < s.re := by
  have ha := summable_norm_aTerm hs
  have hiff : Summable (fun n : ℕ => ‖etaTerm (s - 1) n‖) ↔ 2 < s.re := by
    rw [summable_norm_etaTerm_iff]
    simp only [Complex.sub_re, Complex.one_re]
    constructor <;> intro h <;> linarith
  rw [← hiff]
  constructor
  · intro hR
    have h2 : Summable (fun n : ℕ => ‖rightTerm s n‖ + ‖aTerm s n‖) := hR.add ha
    have hle : ∀ n : ℕ, ‖etaTerm (s - 1) n‖ ≤ (1 / 2 : ℝ) * (‖rightTerm s n‖ + ‖aTerm s n‖) := by
      intro n
      have heq : 2 * etaTerm (s - 1) n = rightTerm s n - aTerm s n := by
        rw [rightTerm_eq]; ring
      have hn : 2 * ‖etaTerm (s - 1) n‖ = ‖rightTerm s n - aTerm s n‖ := by
        rw [← heq, norm_mul, Complex.norm_ofNat]
      have htri : ‖rightTerm s n - aTerm s n‖ ≤ ‖rightTerm s n‖ + ‖aTerm s n‖ := norm_sub_le _ _
      linarith
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (h2.mul_left (1 / 2))
  · intro heta
    have hle : ∀ n : ℕ, ‖rightTerm s n‖ ≤ ‖aTerm s n‖ + 2 * ‖etaTerm (s - 1) n‖ := by
      intro n
      rw [rightTerm_eq]
      calc
        ‖aTerm s n + 2 * etaTerm (s - 1) n‖
          ≤ ‖aTerm s n‖ + ‖2 * etaTerm (s - 1) n‖ := norm_add_le _ _
        _ = ‖aTerm s n‖ + 2 * ‖etaTerm (s - 1) n‖ := by rw [norm_mul, Complex.norm_ofNat]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (ha.add (heta.mul_left 2))

/-! ### Part B: Integral bound, convergence, and holomorphy of `etaSeries` -/

private lemma hasDerivAt_cpow_neg (w : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-w)) (-w * (t : ℂ) ^ (-w - 1)) t := by
  have hlog : HasDerivAt (fun x : ℝ => -w * (Real.log x : ℂ)) (-w * ((t⁻¹ : ℝ) : ℂ)) t :=
    ((Real.hasDerivAt_log ht.ne').ofReal_comp).const_mul (-w)
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-w * (Real.log x : ℂ)))
      (Complex.exp (-w * (Real.log t : ℂ)) * (-w * ((t⁻¹ : ℝ) : ℂ))) t :=
    hlog.cexp
  have hcongr : ∀ᶠ x : ℝ in 𝓝 t, (x : ℂ) ^ (-w) = Complex.exp (-w * (Real.log x : ℂ)) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [Complex.cpow_def_of_ne_zero hxc, Complex.ofReal_log hx.le, mul_comm]
  have heq_deriv : Complex.exp (-w * (Real.log t : ℂ)) * (-w * ((t⁻¹ : ℝ) : ℂ)) =
      -w * (t : ℂ) ^ (-w - 1) := by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.ofReal_log ht.le, mul_comm (-w), ← Complex.cpow_def_of_ne_zero htc]
    rw [Complex.ofReal_inv, ← Complex.cpow_neg_one (t : ℂ)]
    calc
      (t : ℂ) ^ (-w) * (-w * (t : ℂ) ^ (-1 : ℂ))
        = -w * ((t : ℂ) ^ (-w) * (t : ℂ) ^ (-1 : ℂ)) := by ring
      _ = -w * (t : ℂ) ^ (-w + (-1 : ℂ)) := by rw [← Complex.cpow_add _ _ htc]
      _ = -w * (t : ℂ) ^ (-w - 1) := by ring_nf
  rw [heq_deriv] at hexp
  exact hexp.congr_of_eventuallyEq hcongr

private lemma pairTerm_eq_integral (k : ℕ) (w : ℂ) :
    pairTerm k w =
      ∫ t in ((2 * k + 1 : ℕ) : ℝ)..((2 * k + 2 : ℕ) : ℝ), w * (t : ℂ) ^ (-w - 1) := by
  let a : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  let b : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; norm_num
  have hint_cont : ContinuousOn (fun t : ℝ => -w * (t : ℂ) ^ (-w - 1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have htne : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr htne)).continuousWithinAt).const_mul (-w)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-w)) (-w * (t : ℂ) ^ (-w - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_cpow_neg w (lt_of_lt_of_le ha ht.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable
  have hneg : (∫ t in a..b, -w * (t : ℂ) ^ (-w - 1)) = -(∫ t in a..b, w * (t : ℂ) ^ (-w - 1)) := by
    simp_rw [neg_mul]
    exact intervalIntegral.integral_neg
  rw [hneg] at hftc
  have heq : (∫ t in a..b, w * (t : ℂ) ^ (-w - 1)) = (a : ℂ) ^ (-w) - (b : ℂ) ^ (-w) := by
    linear_combination -hftc
  rw [heq]
  unfold pairTerm
  have ha' : (a : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := rfl
  have hb' : (b : ℂ) = ((2 * k + 2 : ℕ) : ℂ) := rfl
  rw [ha', hb', Complex.cpow_neg, Complex.cpow_neg, inv_eq_one_div, inv_eq_one_div]

private lemma norm_pairTerm_le (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ‖pairTerm k w‖ ≤ ‖w‖ * ((k : ℝ) + 1) ^ (-(w.re + 1)) := by
  rw [pairTerm_eq_integral k w]
  let a : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  let b : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; norm_num
  have hbound : ∀ t ∈ Set.uIoc a b,
      ‖w * (t : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * ((k : ℝ) + 1) ^ (-(w.re + 1)) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkt : (k : ℝ) + 1 ≤ t := by
      have ha_ge : (k : ℝ) + 1 ≤ a := by dsimp [a]; push_cast; linarith
      exact le_trans ha_ge ht.1.le
    have htpos : 0 < t := lt_of_lt_of_le hk1 hkt
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-w - 1).re = -(w.re + 1) := by simp; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    exact Real.rpow_le_rpow_of_nonpos hk1 hkt (by linarith)
  have hlen : |b - a| = 1 := by
    dsimp [a, b]
    push_cast
    norm_num
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hlen, mul_one] at hres
  exact hres

private lemma norm_pairTerm_le_box (k : ℕ) {δ R : ℝ} (hδ : 0 < δ) {w : ℂ}
    (hw_re : δ < w.re) (hw_norm : ‖w‖ < R) :
    ‖pairTerm k w‖ ≤ R * ((k : ℝ) + 1) ^ (-(δ + 1)) := by
  have hw0 : 0 < w.re := lt_trans hδ hw_re
  have h1 := norm_pairTerm_le k hw0
  have hpow : ((k : ℝ) + 1) ^ (-(w.re + 1)) ≤ ((k : ℝ) + 1) ^ (-(δ + 1)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) ?_
    linarith
  calc
    ‖pairTerm k w‖ ≤ ‖w‖ * ((k : ℝ) + 1) ^ (-(w.re + 1)) := h1
    _ ≤ R * ((k : ℝ) + 1) ^ (-(δ + 1)) :=
      mul_le_mul hw_norm.le hpow (by positivity) (le_trans (norm_nonneg w) hw_norm.le)

private lemma summable_pairTerm {w : ℂ} (hw : 0 < w.re) :
    Summable (fun k : ℕ => pairTerm k w) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_pairTerm_le k hw) ?_
  exact (summable_rpow_nat_add_one.mpr (by linarith)).mul_left ‖w‖

private lemma differentiable_pairTerm (k : ℕ) : Differentiable ℂ (pairTerm k) := by
  unfold pairTerm
  have h1 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k))
  have h2 : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k + 1))
  have hd1 : Differentiable ℂ (fun w : ℂ => ((2 * k + 1 : ℕ) : ℂ) ^ w) :=
    differentiable_id.const_cpow (Or.inl h1)
  have hd2 : Differentiable ℂ (fun w : ℂ => ((2 * k + 2 : ℕ) : ℂ) ^ w) :=
    differentiable_id.const_cpow (Or.inl h2)
  have hnz1 : ∀ w : ℂ, ((2 * k + 1 : ℕ) : ℂ) ^ w ≠ 0 := fun w =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1)
  have hnz2 : ∀ w : ℂ, ((2 * k + 2 : ℕ) : ℂ) ^ w ≠ 0 := fun w =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2)
  exact ((differentiable_const 1).div hd1 hnz1).sub ((differentiable_const 1).div hd2 hnz2)

private lemma differentiableOn_etaSeries :
    DifferentiableOn ℂ etaSeries {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀
  change 0 < w₀.re at hw₀
  let δ : ℝ := w₀.re / 2
  let R : ℝ := ‖w₀‖ + 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let V : Set ℂ := {w : ℂ | δ < w.re ∧ ‖w‖ < R}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hw₀V : w₀ ∈ V := ⟨by dsimp [δ]; linarith, by dsimp [R]; linarith⟩
  have hu : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) :=
    (summable_rpow_nat_add_one.mpr (by linarith)).mul_left R
  have hdiffV : DifferentiableOn ℂ etaSeries V :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k => (differentiable_pairTerm k).differentiableOn) hV_open
      (fun k w hw => norm_pairTerm_le_box k hδ hw.1 hw.2)
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hw₀V)).differentiableWithinAt

/-! ### Part C: Holomorphy of `dirichletEta` on `Re w > 0` -/

private lemma hasDerivAt_two_cpow_one_sub :
    HasDerivAt (fun w : ℂ => (2 : ℂ) ^ (1 - w)) (-Complex.log 2) 1 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hlin : HasDerivAt (fun w : ℂ => Complex.log 2 * (1 - w)) (-Complex.log 2) 1 := by
    have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1 : ℂ) 1 :=
      (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
    simpa using hsub.const_mul (Complex.log 2)
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (Complex.log 2 * (1 - w)))
      (Complex.exp (Complex.log 2 * (1 - 1)) * (-Complex.log 2)) 1 := hlin.cexp
  simp only [sub_self, mul_zero, Complex.exp_zero, one_mul] at hexp
  refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [Complex.cpow_def_of_ne_zero h2]

private lemma continuousAt_dirichletEta_one : ContinuousAt dirichletEta 1 := by
  have hslope : Tendsto (fun w : ℂ => (1 - (2 : ℂ) ^ (1 - w)) / (w - 1))
      (𝓝[≠] 1) (𝓝 (Complex.log 2)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hasDerivAt_two_cpow_one_sub).neg
    simp only [neg_neg] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    simp only [slope_def_field, sub_self, Complex.cpow_zero]
    ring
  have hprod := hslope.mul riemannZeta_residue_one
  rw [mul_one] at hprod
  have hlog : Complex.log 2 = (Real.log 2 : ℂ) := by simp
  have heta1 : dirichletEta 1 = (Real.log 2 : ℂ) := by simp [dirichletEta]
  rw [hlog, ← heta1] at hprod
  have hlim : Tendsto dirichletEta (𝓝[≠] 1) (𝓝 (dirichletEta 1)) := by
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
    have hw1 : w ≠ 1 := hw
    simp only [dirichletEta, hw1, ↓reduceIte]
    field_simp [hw0]
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp hlim ε hε
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with w hw
  by_cases hw1 : w = 1
  · subst hw1; simpa using hε
  · exact hw hw1

private lemma differentiableOn_dirichletEta :
    DifferentiableOn ℂ dirichletEta {w : ℂ | 0 < w.re} := by
  have hU_open : IsOpen {w : ℂ | 0 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hU_nhds : {w : ℂ | 0 < w.re} ∈ 𝓝 (1 : ℂ) :=
    hU_open.mem_nhds (by simp)
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU_nhds).mp ⟨?_, ?_⟩
  · intro w hw
    have hw1 : w ≠ 1 := hw.2
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) w := by
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have hcpow : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (1 - z)) w :=
        ((differentiable_const 1).sub differentiable_id).const_cpow (Or.inl h2) w
      exact ((differentiableAt_const 1).sub hcpow).mul (differentiableAt_riemannZeta hw1)
    have heq : dirichletEta =ᶠ[𝓝 w] (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) := by
      filter_upwards [isOpen_ne.mem_nhds hw1] with z hz
      simp [dirichletEta, hz]
    exact (hd2.congr_of_eventuallyEq heq).differentiableWithinAt
  · exact continuousAt_dirichletEta_one

/-! ### Part D: Identity `etaSeries = dirichletEta` and partial-sum convergence -/

private lemma etaSeries_eq_dirichletEta_of_one_lt {w : ℂ} (hw : 1 < w.re) :
    etaSeries w = dirichletEta w := by
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hw; norm_num at hw
  let f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ w
  have hf_norm : Summable (fun n : ℕ => ‖f n‖) := by
    have heq : (fun n : ℕ => ‖f n‖) = (fun n : ℕ => ((n : ℝ) + 1) ^ (-w.re)) := by
      ext n
      simp only [f, one_div, norm_inv, norm_nat_add_one_cpow]
      rw [← Real.rpow_neg (by positivity)]
    rw [heq]
    exact summable_rpow_nat_add_one.mpr hw
  have hf : Summable f := hf_norm.of_norm
  have hzeta : ∑' n : ℕ, f n = riemannZeta w :=
    (zeta_eq_tsum_one_div_nat_add_one_cpow hw).symm
  have hf_even : Summable (fun k : ℕ => f (2 * k)) :=
    hf.comp_injective (fun a b h => by omega)
  have hf_odd : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf.comp_injective (fun a b h => by omega)
  have hsplit := tsum_even_add_odd hf_even hf_odd
  rw [hzeta] at hsplit
  have hodd_term : ∀ k : ℕ, f (2 * k + 1) = (2 : ℂ) ^ (-w) * f k := by
    intro k
    have hk : ((2 * k + 1 : ℕ) : ℂ) + 1 = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; ring
    have hmul := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) w
    dsimp [f]
    rw [show ((2 * k + 1 : ℕ) : ℂ) + 1 = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) from hk]
    rw [hmul, Complex.cpow_neg]
    push_cast
    ring
  have hodd_sum : ∑' k : ℕ, f (2 * k + 1) = (2 : ℂ) ^ (-w) * riemannZeta w := by
    simp_rw [hodd_term, tsum_mul_left, hzeta]
  have heven_sum : ∑' k : ℕ, f (2 * k) = riemannZeta w - (2 : ℂ) ^ (-w) * riemannZeta w := by
    linear_combination hsplit - hodd_sum
  have heta_eq : etaSeries w = (∑' k : ℕ, f (2 * k)) - ∑' k : ℕ, f (2 * k + 1) := by
    have hpair : (fun k : ℕ => pairTerm k w) = fun k => f (2 * k) - f (2 * k + 1) := by
      ext k
      simp only [pairTerm, f]
      push_cast
      ring
    unfold etaSeries
    rw [hpair, hf_even.tsum_sub hf_odd]
  rw [heta_eq, heven_sum, hodd_sum]
  have h2pow : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
    conv_lhs => rw [show (1 - w : ℂ) = 1 + (-w) by ring]
    rw [Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  simp only [dirichletEta, hw1, ↓reduceIte, h2pow]
  ring

private lemma etaSeries_eq_dirichletEta {w : ℂ} (hw : 0 < w.re) :
    etaSeries w = dirichletEta w := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    · have : 0 ≤ b * y.re := mul_nonneg hb hy.le
      have : 0 < a * x.re := mul_pos ha' hx
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have hAn1 : AnalyticOnNhd ℂ etaSeries U := differentiableOn_etaSeries.analyticOnNhd hU_open
  have hAn2 : AnalyticOnNhd ℂ dirichletEta U := differentiableOn_dirichletEta.analyticOnNhd hU_open
  have hEq_nhds : etaSeries =ᶠ[𝓝 (2 : ℂ)] dirichletEta := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact etaSeries_eq_dirichletEta_of_one_lt hz
  exact hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2 hU_conn
    (by change (0 : ℝ) < (2 : ℂ).re; norm_num) hEq_nhds hw

private lemma sum_eta_even (w : ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M), etaTerm w n = ∑ k ∈ Finset.range M, pairTerm k w := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have heven : etaTerm w (2 * k) = 1 / ((2 * k + 1 : ℕ) : ℂ) ^ w := by
      unfold etaTerm
      rw [pow_mul, neg_one_sq, one_pow]
      push_cast
      ring
    have hodd : etaTerm w (2 * k + 1) = - (1 / ((2 * k + 2 : ℕ) : ℂ) ^ w) := by
      unfold etaTerm
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      push_cast
      ring
    rw [heven, hodd]
    unfold pairTerm
    ring

private lemma tendsto_eta_partialSum {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, etaTerm w n) atTop (𝓝 (dirichletEta w)) := by
  have hdiv : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun n hn => Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)⟩
  have hpair_lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N / 2), pairTerm k w)
      atTop (𝓝 (etaSeries w)) :=
    ((summable_pairTerm hw).hasSum.tendsto_sum_nat).comp hdiv
  have hrem_norm : Tendsto (fun N : ℕ => ‖etaTerm w (2 * (N / 2))‖) atTop (𝓝 0) := by
    have hmul2 : Tendsto (fun N : ℕ => 2 * (N / 2)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b + 1, fun n hn => by omega⟩
    have hrpow : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-w.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-w.re)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hw
      have h2 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact h1.comp h2
    convert hrpow.comp hmul2 using 2 with N
    rw [norm_etaTerm]
    dsimp only [Function.comp_apply]
  have hdiff_lim : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, etaTerm w n) - ∑ k ∈ Finset.range (N / 2), pairTerm k w)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ hrem_norm
    intro N
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · have hk : 2 * k / 2 = k := by omega
      rw [hk, sum_eta_even, sub_self, norm_zero]
      exact norm_nonneg _
    · have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk, Finset.sum_range_succ, sum_eta_even, add_sub_cancel_left]
  have hsum := hpair_lim.add hdiff_lim
  rw [add_zero, etaSeries_eq_dirichletEta hw] at hsum
  refine hsum.congr (fun N => ?_)
  ring

end OMA.P_mo_142629

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_142629.main := by
  intro s hs
  have hw : 0 < (s - 1).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have ha_lim : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, OMA.P_mo_142629.aTerm s n)
      Filter.atTop (𝓝 (∑' n : ℕ, OMA.P_mo_142629.aTerm s n)) :=
    (OMA.P_mo_142629.summable_aTerm hs).hasSum.tendsto_sum_nat
  have heta_lim : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, OMA.P_mo_142629.etaTerm (s - 1) n)
      Filter.atTop (𝓝 (OMA.S_mo_142629.dirichletEta (s - 1))) :=
    OMA.P_mo_142629.tendsto_eta_partialSum hw
  let A : ℂ := ∑' n : ℕ, OMA.P_mo_142629.aTerm s n
  let leftSum : ℂ := A - 2 * OMA.S_mo_142629.dirichletEta (s - 1)
  let rightSum : ℂ := A + 2 * OMA.S_mo_142629.dirichletEta (s - 1)
  refine ⟨leftSum, rightSum, ?_, ?_, ?_, ?_, ?_⟩
  · have hlim : Filter.Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.range N, OMA.P_mo_142629.aTerm s n) -
          2 * ∑ n ∈ Finset.range N, OMA.P_mo_142629.etaTerm (s - 1) n)
        Filter.atTop (𝓝 leftSum) :=
      ha_lim.sub (heta_lim.const_mul 2)
    refine hlim.congr fun N => ?_
    simp_rw [OMA.P_mo_142629.leftTerm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  · have hlim : Filter.Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.range N, OMA.P_mo_142629.aTerm s n) +
          2 * ∑ n ∈ Finset.range N, OMA.P_mo_142629.etaTerm (s - 1) n)
        Filter.atTop (𝓝 rightSum) :=
      ha_lim.add (heta_lim.const_mul 2)
    refine hlim.congr fun N => ?_
    simp_rw [OMA.P_mo_142629.rightTerm_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  · have hs1 : s - 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    have h1s : 1 - s ≠ 0 := by
      intro h
      apply hs1
      linear_combination -h
    dsimp only [leftSum, rightSum]
    field_simp [hs1, h1s]
    ring
  · exact OMA.P_mo_142629.summable_norm_leftTerm_iff hs
  · exact OMA.P_mo_142629.summable_norm_rightTerm_iff hs
