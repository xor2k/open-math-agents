import OMAStatements.S_mo_226484
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OMA.Mo226484

noncomputable section

private abbrev X := OnePoint ℕ
private abbrev V := C(X, ℝ)
private abbrev A := V →L[ℝ] V

local instance : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private def zeroLimit (f : ℕ → ℝ) (hf : ∀ᶠ n in atTop, f n = 0) : V :=
  OnePoint.continuousMapMkNat f 0
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
      (hf.mono fun _ hn => hn.symm))

@[simp] private lemma zeroLimit_nat (f : ℕ → ℝ) (hf) (n : ℕ) :
    zeroLimit f hf (n : X) = f n := rfl

@[simp] private lemma zeroLimit_infty (f : ℕ → ℝ) (hf) :
    zeroLimit f hf OnePoint.infty = 0 := rfl

-- The atom at zero carries the eigenvalue 1.
private def e : V := zeroLimit (fun n => if n = 0 then 1 else 0)
  ((eventually_ge_atTop 1).mono fun n hn => if_neg (by omega))

@[simp] private lemma e_zero : e (0 : ℕ) = 1 := rfl
@[simp] private lemma e_succ (n : ℕ) : e (n + 1 : ℕ) = 0 := by simp [e]
@[simp] private lemma e_infty : e OnePoint.infty = 0 := rfl

private def shiftPart (f : V) : V :=
  OnePoint.continuousMapMkNat (fun n => if n = 0 then 0 else (1 / 2) * f (n + 1 : ℕ))
    ((1 / 2) * f OnePoint.infty) (by
      have h := (OnePoint.continuous_iff_from_nat f).mp f.continuous
      have hs := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (h.comp (tendsto_add_atTop_nat 1))
      apply hs.congr'
      exact (eventually_ge_atTop 1).mono fun n hn => (if_neg (by omega)).symm)

@[simp] private lemma shiftPart_zero (f : V) : shiftPart f (0 : ℕ) = 0 := rfl
@[simp] private lemma shiftPart_succ (f : V) (n : ℕ) :
    shiftPart f (n + 1 : ℕ) = (1 / 2) * f (n + 1 + 1 : ℕ) := by simp [shiftPart,
      OnePoint.continuousMapMkNat, OnePoint.continuousMapMkDiscrete, OnePoint.continuousMapMk]
@[simp] private lemma shiftPart_infty (f : V) :
    shiftPart f OnePoint.infty = (1 / 2) * f OnePoint.infty := rfl

private def S : A :=
  ({ toFun := shiftPart
     map_add' := by
       intro f g
       ext x
       refine OnePoint.rec ?_ (fun n => ?_) x
       · simp [mul_add]
       · cases n <;> simp [mul_add]
     map_smul' := by
       intro r f
       ext x
       refine OnePoint.rec ?_ (fun n => ?_) x
       · simp [mul_left_comm]
       · cases n <;> simp [mul_left_comm] } : V →ₗ[ℝ] V).mkContinuous (1 / 2) (by
    intro f
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    refine OnePoint.rec ?_ (fun n => ?_) x
    · simpa [Real.norm_eq_abs, abs_mul] using
        mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f OnePoint.infty)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · cases n with
      | zero => change ‖shiftPart f (0 : ℕ)‖ ≤ _; simp
      | succ n =>
        simpa [Real.norm_eq_abs, abs_mul] using
          mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f (n + 1 + 1 : ℕ))
            (by norm_num : (0 : ℝ) ≤ 1 / 2))

@[simp] private lemma S_zero (f : V) : S f (0 : ℕ) = 0 := shiftPart_zero f
@[simp] private lemma S_succ (f : V) (n : ℕ) :
    S f (n + 1 : ℕ) = (1 / 2) * f (n + 1 + 1 : ℕ) := shiftPart_succ f n
@[simp] private lemma S_infty (f : V) :
    S f OnePoint.infty = (1 / 2) * f OnePoint.infty := shiftPart_infty f

private lemma norm_S : ‖S‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _

private def P : A := (ContinuousMap.evalCLM ℝ ((0 : ℕ) : X)).smulRight e

private lemma P_apply (f : V) : P f = f (0 : ℕ) • e := rfl

private def T : A := P + S

@[simp] private lemma T_zero (f : V) : T f (0 : ℕ) = f (0 : ℕ) := by
  simp [T, P_apply]
@[simp] private lemma T_succ (f : V) (n : ℕ) :
    T f (n + 1 : ℕ) = (1 / 2) * f (n + 1 + 1 : ℕ) := by simp [T, P_apply]
@[simp] private lemma T_infty (f : V) :
    T f OnePoint.infty = (1 / 2) * f OnePoint.infty := by simp [T, P_apply]

private lemma T_pos (f : V) (hf : 0 ≤ f) : 0 ≤ T f := by
  intro x
  have h (y : X) : 0 ≤ f y := hf y
  refine OnePoint.rec ?_ (fun n => ?_) x
  · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (h OnePoint.infty)
  · cases n with
    | zero => simpa using h (0 : ℕ)
    | succ n =>
      simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (h (n + 1 + 1 : ℕ))

private lemma Se : S e = 0 := by
  ext x
  refine OnePoint.rec ?_ (fun n => ?_) x
  · simp
  · cases n <;> simp

private lemma PP : P * P = P := by
  ext f
  simp [P_apply]

private lemma SP : S * P = 0 := by
  ext f
  simp [P_apply, Se]

private lemma e_ne_zero : e ≠ 0 := by
  intro h
  have := congrArg (fun f : V => f (0 : ℕ)) h
  simp at this

private lemma Te : T e = e := by simp [T, P_apply, Se]

private lemma eigenspace_T :
    Module.End.eigenspace (T : V →ₗ[ℝ] V) 1 = ℝ ∙ e := by
  apply le_antisymm
  · intro f hf
    have hfix : T f = f := by simpa using Module.End.mem_eigenspace_iff.mp hf
    have hS : S (S f) = S f := by
      nth_rw 2 [← hfix]
      change S (S f) = S (P f + S f)
      simp [P_apply, Se]
    have hnorm := S.le_opNorm (S f)
    rw [hS] at hnorm
    have hzero : S f = 0 := by
      apply norm_eq_zero.mp
      nlinarith [mul_le_mul_of_nonneg_right norm_S (norm_nonneg (S f)), norm_nonneg (S f)]
    exact Submodule.mem_span_singleton.mpr ⟨f (0 : ℕ), by
      simpa [T, P_apply, hzero] using hfix⟩
  · apply Submodule.span_le.mpr
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    apply Module.End.mem_eigenspace_iff.mpr
    simpa using Te

private lemma T_eigenvalue : Module.End.HasEigenvalue (T : V →ₗ[ℝ] V) 1 :=
  Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using Te), e_ne_zero⟩)

set_option maxHeartbeats 1500000 in
private lemma T_spectral_bound {b : ℝ} (hb : b ∈ spectrum ℝ T) (hb1 : b ≠ 1) :
    |b| ≤ 1 / 2 := by
  by_contra! h
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at h
  have hS : IsUnit (algebraMap ℝ A b - S) := by
    apply spectrum.notMem_iff.mp
    intro hmem
    have hh : ‖b‖ ≤ ‖S‖ * ‖(1 : A)‖ := spectrum.norm_le_norm_mul_of_mem (𝕜 := ℝ) (A := A) (a := S) (k := b) hmem
    have hone : ‖(1 : A)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro f
      simp
    have hmul := mul_le_mul_of_nonneg_left hone (norm_nonneg S)
    rw [Real.norm_eq_abs] at hh
    rw [mul_one] at hmul
    exact (not_le_of_gt h) (hh.trans (hmul.trans norm_S))
  let c : ℝ := -b⁻¹
  let d : ℝ := (b - 1)⁻¹
  have hc : c * b = -1 := by simp [c, hb0]
  have hcd : c + d + c * d = 0 := by
    dsimp [c, d]
    field_simp [hb0, sub_ne_zero.mpr hb1]
    ring
  have mul_proj (r s : ℝ) :
      (1 + r • P) * (1 + s • P) = 1 + (r + s + r * s) • P := by
    simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_smul_comm, PP, add_smul]
    abel
  have hP : IsUnit (1 + c • P) := by
    refine ⟨⟨1 + c • P, 1 + d • P, ?_, ?_⟩, rfl⟩
    · rw [mul_proj, hcd, zero_smul, add_zero]
    · rw [mul_proj, add_comm d c, mul_comm d c, hcd, zero_smul, add_zero]
  have hneg : (-1 : ℝ) • P = -P := neg_one_smul ℝ P
  -- Factor the resolvent using the idempotent and the shift.
  have heq : (algebraMap ℝ A b - S) * (1 + c • P) =
      algebraMap ℝ A b - T := by
    rw [mul_add, mul_one, mul_smul_comm, sub_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, SP, sub_zero, smul_smul, hc, hneg, T]
    abel
  exact (spectrum.notMem_iff.mpr (heq ▸ hS.mul hP)) hb

private lemma T_gap : sSup ((fun b : ℝ => |b|) '' (spectrum ℝ T \ {1})) < 1 := by
  by_cases h : ((fun b : ℝ => |b|) '' (spectrum ℝ T \ {1})).Nonempty
  · refine (csSup_le (a := 1 / 2) h ?_).trans_lt (by norm_num)
    rintro _ ⟨b, ⟨hb, hb1⟩, rfl⟩
    exact T_spectral_bound hb hb1
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    norm_num

-- The mass halves at each step, compensating for the factor of 1/2 in the backward shift.
private def mass (n : ℕ) : ℝ≥0 := (1 / 2) ^ (n + 1)

private def ν : Measure X :=
  Measure.sum (fun n : ℕ => (mass n : ℝ≥0∞) • Measure.dirac (n : X))

local instance : IsProbabilityMeasure ν := by
  constructor
  rw [ν, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hr : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hs : Summable mass := by
    change Summable (fun n : ℕ => (1 / 2 : ℝ≥0) ^ (n + 1))
    simp_rw [pow_succ]
    exact (NNReal.summable_geometric hr).mul_right (1 / 2)
  rw [← ENNReal.coe_tsum hs]
  have hsum : (∑' n, mass n) = 1 := by
    have hsub : (1 - 1 / 2 : ℝ≥0) = 1 / 2 := tsub_eq_of_eq_add (by norm_num)
    simp only [mass, pow_succ, tsum_mul_right, NNReal.tsum_geometric hr, hsub]
    exact inv_mul_cancel₀ (by positivity)
  rw [hsum, ENNReal.coe_one]

private def w (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

private lemma w_succ (n : ℕ) : w (n + 1) = w n * (1 / 2) := pow_succ _ _

private def weightedNorm (f : V) (n : ℕ) : ℝ := w n * |f (n : X)|

private lemma weightedNorm_nonneg (f : V) (n : ℕ) : 0 ≤ weightedNorm f n := by
  unfold weightedNorm w
  positivity

private lemma summableWeightedNorm (f : V) : Summable (weightedNorm f) := by
  have hgeo : Summable w := by
    change Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
    simp_rw [pow_succ]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_right (1 / 2)
  refine (hgeo.mul_right ‖f‖).of_nonneg_of_le (weightedNorm_nonneg f) (fun n => ?_)
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (n : X))
    (by unfold w; positivity)

private lemma integral_abs_eq_tsum (f : V) :
    (∫ x, |f x| ∂ν) = ∑' n, weightedNorm f n := by
  rw [ν, integral_sum_dirac (fun n => ENNReal.coe_ne_top : ∀ n : ℕ, (mass n : ℝ≥0∞) ≠ ∞)]
  simp [weightedNorm, w, mass]

private lemma integral_contraction (f : V) :
    (∫ x, |T f x| ∂ν) ≤ 1 * ∫ x, |f x| ∂ν := by
  simp only [integral_abs_eq_tsum, one_mul]
  rw [(summableWeightedNorm (T f)).tsum_eq_zero_add,
    (summableWeightedNorm f).tsum_eq_zero_add]
  have hzero : weightedNorm (T f) 0 = weightedNorm f 0 := by simp [weightedNorm]
  have htail (n : ℕ) : weightedNorm (T f) (n + 1) = weightedNorm f (n + 1 + 1) := by
    simp only [weightedNorm, T_succ, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      w_succ (n + 1)]
    ring
  simp only [hzero, htail]
  have hs := (summable_nat_add_iff (f := weightedNorm f) 1).2 (summableWeightedNorm f)
  rw [hs.tsum_eq_zero_add]
  linarith [weightedNorm_nonneg f 1]

private abbrev W := Lp ℝ 1 ν
private def J : V →L[ℝ] W := ContinuousMap.toLp 1 ν ℝ

private lemma norm_J (f : V) : ‖J f‖ = ∫ x, |f x| ∂ν := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 1) ν (𝕜 := ℝ) f).mono
    fun x hx => by
      change ‖((ContinuousMap.toLp 1 ν ℝ f : W) : X → ℝ) x‖ = |f x|
      rw [Real.norm_eq_abs, hx])

private lemma norm_contraction (f : V) : ‖J (T f)‖ ≤ 1 * ‖J f‖ := by
  simpa only [norm_J] using integral_contraction f

private lemma dense_J : DenseRange (J : V → W) :=
  ContinuousMap.toLp_denseRange ℝ ν ℝ (by simp)

private def Tbar : W →L[ℝ] W := (J.comp T).toLinearMap.extendOfNorm J.toLinearMap

private lemma Tbar_J (f : V) : Tbar (J f) = J (T f) :=
  LinearMap.extendOfNorm_eq dense_J ⟨1, norm_contraction⟩ f

-- On the first N positive integers, consecutive terms have ratio -2.
private def test (N : ℕ) : V :=
  zeroLimit (fun | 0 => 0 | n + 1 => if n < N then (-2 : ℝ) ^ n else 0)
    ((eventually_ge_atTop (N + 1)).mono fun n hn => by
      cases n with
      | zero => rfl
      | succ n => exact if_neg (by omega))

@[simp] private lemma test_zero (N : ℕ) : test N (0 : ℕ) = 0 := rfl
@[simp] private lemma test_succ (N n : ℕ) :
    test N (n + 1 : ℕ) = if n < N then (-2 : ℝ) ^ n else 0 := rfl

private lemma norm_J_tail (f : V) (hf : f (0 : ℕ) = 0) :
    ‖J f‖ = ∑' n, weightedNorm f (n + 1) := by
  rw [norm_J, integral_abs_eq_tsum, (summableWeightedNorm f).tsum_eq_zero_add]
  simp [weightedNorm, hf]

private lemma w_pow (n : ℕ) : w (n + 1) * |(-2 : ℝ) ^ n| = 1 / 4 := by
  rw [w, abs_pow, show |(-2 : ℝ)| = 2 by norm_num]
  change (1 / 2 : ℝ) ^ (n + 2) * 2 ^ n = 1 / 4
  rw [pow_add]
  calc
    (1 / 2 : ℝ) ^ n * (1 / 2) ^ 2 * 2 ^ n =
        (1 / 2) ^ 2 * ((1 / 2) ^ n * 2 ^ n) := by ring
    _ = 1 / 4 := by rw [← mul_pow]; norm_num

private lemma norm_J_test (N : ℕ) : ‖J (test N)‖ = (N : ℝ) / 4 := by
  rw [norm_J_tail _ (test_zero _)]
  have heval (n : ℕ) : weightedNorm (test N) (n + 1) =
      if n < N then 1 / 4 else 0 := by
    by_cases hn : n < N
    · simpa only [weightedNorm, test_succ, if_pos hn] using w_pow n
    · simp [weightedNorm, hn]
  simp only [heval]
  rw [tsum_eq_sum (s := Finset.range N)]
  · rw [Finset.sum_congr rfl (fun n hn => if_pos (Finset.mem_range.mp hn))]
    simp [div_eq_mul_inv]
  · intro n hn
    exact if_neg (fun h => hn (Finset.mem_range.mpr h))

private lemma residual_eval (N n : ℕ) :
    (test (N + 1) + T (test (N + 1))) (n + 1 : ℕ) =
      if n = N then (-2 : ℝ) ^ n else 0 := by
  simp only [ContinuousMap.add_apply, T_succ, test_succ]
  rcases lt_trichotomy n N with h | rfl | h
  · rw [if_pos (by omega : n < N + 1), if_pos (by omega : n + 1 < N + 1),
      if_neg h.ne, pow_succ]
    ring
  · simp
  · rw [if_neg (by omega : ¬ n < N + 1), if_neg (by omega : ¬ n + 1 < N + 1),
      if_neg h.ne']
    ring

private lemma norm_J_residual (N : ℕ) :
    ‖J (test (N + 1) + T (test (N + 1)))‖ = 1 / 4 := by
  rw [norm_J_tail _ (by simp)]
  have heval (n : ℕ) : weightedNorm (test (N + 1) + T (test (N + 1))) (n + 1) =
      if n = N then 1 / 4 else 0 := by
    unfold weightedNorm
    rw [residual_eval]
    split
    · exact w_pow n
    · simp
  simp only [heval, tsum_ite_eq]

private abbrev B := W →L[ℝ] W

set_option maxHeartbeats 1500000 in
private lemma neg_one_mem_spectrum : (-1 : ℝ) ∈ spectrum ℝ Tbar := by
  by_contra hn
  let R : B := algebraMap ℝ B (-1) - Tbar
  have hunit : IsUnit R := spectrum.notMem_iff.mp hn
  let U : B := ↑hunit.unit⁻¹
  have hleft (u : W) : U (R u) = u := by
    change (U * R) u = u
    rw [show U * R = 1 from hunit.val_inv_mul, one_apply_eq_self]
  obtain ⟨N, hN⟩ := exists_nat_gt ‖U‖
  let f := test (N + 1)
  have heval : R (J f) = -J (f + T f) := by
    simp [R, Tbar_J, sub_eq_add_neg, add_comm]
  have hest : ‖J f‖ ≤ ‖U‖ * ‖R (J f)‖ := by
    conv_lhs => rw [← hleft (J f)]
    exact U.le_opNorm _
  rw [heval, norm_neg, show ‖J (f + T f)‖ = 1 / 4 from norm_J_residual N,
    show ‖J f‖ = ((N + 1 : ℕ) : ℝ) / 4 from norm_J_test (N + 1), Nat.cast_add,
    Nat.cast_one] at hest
  linarith

set_option maxHeartbeats 1500000 in
private lemma no_Tbar_gap :
    ¬ sSup ((fun b : ℝ => |b|) '' (spectrum ℝ Tbar \ {1})) < 1 := by
  have hbdd : BddAbove ((fun b : ℝ => |b|) '' (spectrum ℝ Tbar \ {1})) := by
    refine ⟨‖Tbar‖ * ‖(1 : B)‖, ?_⟩
    rintro _ ⟨b, ⟨hb, _⟩, rfl⟩
    change |b| ≤ ‖Tbar‖ * ‖(1 : B)‖
    rw [← Real.norm_eq_abs]
    exact spectrum.norm_le_norm_mul_of_mem (𝕜 := ℝ) (A := B) (a := Tbar) (k := b) hb
  have hmem : (1 : ℝ) ∈ (fun b : ℝ => |b|) '' (spectrum ℝ Tbar \ {1}) :=
    ⟨-1, ⟨neg_one_mem_spectrum, by norm_num⟩, by norm_num⟩
  exact not_lt_of_ge (le_csSup hbdd hmem)

private lemma counterexample (h : type_of% @OMA.S_mo_226484.main) : False := by
  refine no_Tbar_gap (@h X _ _ _ _ T 1 ν _ Tbar T_pos (by norm_num)
    T_eigenvalue T_gap ?_ integral_contraction Tbar_J)
  rw [eigenspace_T]
  exact finrank_span_singleton e_ne_zero

end

end OMA.Mo226484

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226484.main) :=
  OMA.Mo226484.counterexample
