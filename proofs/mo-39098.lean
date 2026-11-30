import OMAStatements.S_mo_39098
import Mathlib

namespace OMA.P_mo_39098

open MeasureTheory unitInterval OMA.S_mo_39098
open scoped ENNReal

local instance msC : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
local instance bsC : BorelSpace C(I, ℝ) := ⟨rfl⟩

/-- a compact family cannot contain functions jumping by one over shrinking distances -/
lemma key (K : Set C(I, ℝ)) (hK : IsCompact K) (F : ℕ → C(I, ℝ)) (hF : ∀ n, F n ∈ K)
    (a b : ℕ → I) (hab : ∀ n, dist (a n) (b n) ≤ 1 / ((n : ℝ) + 1))
    (h1 : ∀ n, 1 ≤ |F n (b n) - F n (a n)|) : False := by
  obtain ⟨g, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hF
  have hgu : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1 hgu (1 / 3) (by norm_num)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hlim (1 / 3) (by norm_num)
  obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt hδ
  have hn1 := hN1 (max N1 N2) (le_max_left _ _)
  have hφn : max N1 N2 ≤ φ (max N1 N2) := hφ.id_le _
  set n := max N1 N2 with hn
  have hd : dist (a (φ n)) (b (φ n)) < δ := by
    calc dist (a (φ n)) (b (φ n)) ≤ 1 / ((φ n : ℝ) + 1) := hab _
      _ ≤ 1 / ((N2 : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (N2 : ℝ) ≤ φ n := by exact_mod_cast (le_max_right N1 N2).trans hφn
          linarith
      _ < δ := hN2
  have hgab := hg hd
  have e1 := ContinuousMap.dist_apply_le_dist (f := F (φ n)) (g := g) (a (φ n))
  have e2 := ContinuousMap.dist_apply_le_dist (f := F (φ n)) (g := g) (b (φ n))
  simp only [Function.comp] at hn1
  rw [Real.dist_eq] at e1 e2 hgab
  have h := h1 (φ n)
  have t1 := abs_sub_le (F (φ n) (b (φ n))) (g (b (φ n))) (F (φ n) (a (φ n)))
  have t2 := abs_sub_le (g (b (φ n))) (g (a (φ n))) (F (φ n) (a (φ n)))
  have c1 : |g (a (φ n)) - g (b (φ n))| = |g (b (φ n)) - g (a (φ n))| := abs_sub_comm _ _
  have c2 : |F (φ n) (a (φ n)) - g (a (φ n))| = |g (a (φ n)) - F (φ n) (a (φ n))| :=
    abs_sub_comm _ _
  linarith

/-- tents of height one moving to zero -/
noncomputable def tent (n : ℕ) : C(I, ℝ) :=
  ⟨fun t => max 0 (1 - |2 * ((n : ℝ) + 2) * (t : ℝ) - 3|), by fun_prop⟩

/-- ramps rising on the k-th of m equal subintervals -/
noncomputable def ramp (m k : ℕ) : C(I, ℝ) :=
  ⟨fun t => max 0 (min 1 ((m : ℝ) * (t : ℝ) - k)), by fun_prop⟩

lemma tent_apply (n : ℕ) (t : I) :
    tent n t = max 0 (1 - |2 * ((n : ℝ) + 2) * (t : ℝ) - 3|) := rfl

lemma ramp_apply (m k : ℕ) (t : I) :
    ramp m k t = max 0 (min 1 ((m : ℝ) * (t : ℝ) - k)) := rfl

lemma tent_zero_of (t : I) (n : ℕ) (hn : ⌈2 / (t : ℝ)⌉₊ ≤ n) : tent n t = 0 := by
  rw [tent_apply]
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  rcases ht0.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have h2 : 2 / (t : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h3 : 2 ≤ (n : ℝ) * t := by
      rw [div_le_iff₀ h] at h2; linarith
    have h4 : 1 ≤ 2 * ((n : ℝ) + 2) * (t : ℝ) - 3 := by nlinarith
    rw [abs_of_nonneg (by linarith)]
    apply max_eq_left; linarith

/-- clamp telescoping -/
lemma clamp_sum (m : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range m, max 0 (min 1 (x - k)) = max 0 (min (m : ℝ) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rcases le_total x 0 with h1 | h1 <;> rcases le_total x m with h2 | h2 <;>
      rcases le_total x (m + 1) with h3 | h3 <;>
      simp only [min_def, max_def] <;> split_ifs <;> linarith

lemma clamp_mono {x y : ℝ} (h : x ≤ y) : max 0 (min 1 x) ≤ max 0 (min 1 y) :=
  max_le_max le_rfl (min_le_min le_rfl h)

lemma ramp_sum (n : ℕ) (t : I) :
    ∑ k ∈ Finset.range (n + 1), ramp (n + 1) k t = ((n : ℝ) + 1) * t := by
  simp only [ramp_apply]
  rw [clamp_sum]
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  push_cast
  have : ((n : ℝ) + 1) * t ≤ (n : ℝ) + 1 := by nlinarith
  rw [min_eq_right this, max_eq_right (by positivity)]

lemma ramp_abs_sum (n : ℕ) (t1 t2 : I) :
    ∑ k ∈ Finset.range (n + 1), |ramp (n + 1) k t2 - ramp (n + 1) k t1| =
      ((n : ℝ) + 1) * |(t2 : ℝ) - t1| := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases le_total (t1 : ℝ) t2 with h | h
  · have hm : ∀ k ∈ Finset.range (n + 1), 0 ≤ ramp (n + 1) k t2 - ramp (n + 1) k t1 := by
      intro k _
      simp only [ramp_apply]
      have := clamp_mono (x := ((n + 1 : ℕ) : ℝ) * t1 - k) (y := ((n + 1 : ℕ) : ℝ) * t2 - k)
        (by have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
            nlinarith)
      linarith
    rw [Finset.sum_congr rfl (fun k hk => abs_of_nonneg (hm k hk)), Finset.sum_sub_distrib,
      ramp_sum, ramp_sum, abs_of_nonneg (by linarith)]
    ring
  · have hm : ∀ k ∈ Finset.range (n + 1), 0 ≤ ramp (n + 1) k t1 - ramp (n + 1) k t2 := by
      intro k _
      simp only [ramp_apply]
      have := clamp_mono (x := ((n + 1 : ℕ) : ℝ) * t2 - k) (y := ((n + 1 : ℕ) : ℝ) * t1 - k)
        (by have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
            nlinarith)
      linarith
    rw [Finset.sum_congr rfl (fun k hk => (abs_sub_comm _ _).trans (abs_of_nonneg (hm k hk))),
      Finset.sum_sub_distrib, ramp_sum, ramp_sum, abs_of_nonpos (by linarith)]
    ring

noncomputable def muA (n : ℕ) : Measure C(I, ℝ) := Measure.dirac (tent n)

noncomputable def muB (n : ℕ) : Measure C(I, ℝ) :=
  ((n : ℝ≥0∞) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (ramp (n + 1) k)

lemma cinv (n : ℕ) : ((n : ℝ≥0∞) + 1)⁻¹ * ((n : ℝ≥0∞) + 1) = 1 :=
  ENNReal.inv_mul_cancel (by positivity) (by simp)

lemma muB_apply (n : ℕ) (s : Set C(I, ℝ)) :
    muB n s = ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), Measure.dirac (ramp (n + 1) k) s := by
  simp [muB]

instance (n : ℕ) : IsProbabilityMeasure (muB n) := by
  constructor
  rw [muB_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  push_cast
  exact cinv n

lemma measurable_eval0 : Measurable (fun f : C(I, ℝ) => f 0) :=
  (continuous_eval_const (0 : I)).measurable

lemma tightZero_of (mu : ℕ → Measure C(I, ℝ))
    (h : ∀ n, mu n ((fun f : C(I, ℝ) => f 0) ⁻¹' {(0 : ℝ)}ᶜ) = 0) : TightAtZero mu := by
  unfold TightAtZero
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  refine ⟨{0}, isCompact_singleton, ?_⟩
  rintro μ ⟨n, rfl⟩
  rw [Measure.map_apply measurable_eval0 (measurableSet_singleton _).compl, h n]
  simp

lemma tent_at_zero (n : ℕ) : tent n 0 = 0 := by
  rw [tent_apply]; norm_num

lemma ramp_at_zero (n k : ℕ) : ramp n k 0 = 0 := by
  rw [ramp_apply]
  simp only [Set.Icc.coe_zero, mul_zero, zero_sub]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma tightA : TightAtZero muA := by
  apply tightZero_of
  intro n
  rw [muA, Measure.dirac_apply' _ ((measurableSet_singleton _).compl.preimage measurable_eval0)]
  simp [tent_at_zero]

lemma tightB : TightAtZero muB := by
  apply tightZero_of
  intro n
  rw [muB_apply]
  rw [Finset.sum_eq_zero, mul_zero]
  intro k _
  rw [Measure.dirac_apply' _ ((measurableSet_singleton _).compl.preimage measurable_eval0)]
  simp [ramp_at_zero]

lemma notTightA : ¬ Tight muA := by
  intro hT
  unfold Tight at hT
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT
  obtain ⟨K, hK, hKμ⟩ := hT (1 / 2) (by norm_num)
  have hF : ∀ n, tent n ∈ K := by
    intro n
    by_contra hn
    have := hKμ (muA n) ⟨n, rfl⟩
    rw [muA, Measure.dirac_apply_of_mem (Set.mem_compl hn)] at this
    norm_num at this
  have ha : ∀ n : ℕ, 3 / (2 * ((n : ℝ) + 2)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  have hb : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  refine key K hK tent hF (fun n => ⟨_, ha n⟩) (fun n => ⟨_, hb n⟩) ?_ ?_
  · intro n
    rw [Subtype.dist_eq, Real.dist_eq]
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have : 3 / (2 * ((n : ℝ) + 2)) - 1 / ((n : ℝ) + 2) = 1 / (2 * ((n : ℝ) + 2)) := by
      field_simp; ring
    rw [this, abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro n
    simp only [tent_apply]
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have e1 : 2 * ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) - 3 = -1 := by field_simp; ring
    have e2 : 2 * ((n : ℝ) + 2) * (3 / (2 * ((n : ℝ) + 2))) - 3 = 0 := by field_simp; ring
    rw [e1, e2]
    norm_num

lemma notTightB : ¬ Tight muB := by
  intro hT
  unfold Tight at hT
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT
  obtain ⟨K, hK, hKμ⟩ := hT (1 / 2) (by norm_num)
  have hex : ∀ n, ∃ k, k < n + 1 ∧ ramp (n + 1) k ∈ K := by
    intro n
    by_contra hn
    push Not at hn
    have := hKμ (muB n) ⟨n, rfl⟩
    rw [muB_apply] at this
    rw [Finset.sum_congr rfl (fun k hk => Measure.dirac_apply_of_mem
      (Set.mem_compl (hn k (Finset.mem_range.1 hk))))] at this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    push_cast at this
    rw [cinv n] at this
    norm_num at this
  choose kk hkk hkK using hex
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hkr : ∀ n, ((kk n : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    intro n; have := hkk n; exact_mod_cast this
  have ha : ∀ n : ℕ, ((kk n : ℕ) : ℝ) / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    constructor
    · positivity
    · rw [div_le_one (hn1 n)]; linarith [hkr n]
  have hb : ∀ n : ℕ, (((kk n : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    constructor
    · positivity
    · rw [div_le_one (hn1 n)]; exact hkr n
  refine key K hK (fun n => ramp (n + 1) (kk n)) hkK (fun n => ⟨_, ha n⟩)
    (fun n => ⟨_, hb n⟩) ?_ ?_
  · intro n
    rw [Subtype.dist_eq, Real.dist_eq]
    have : ((kk n : ℕ) : ℝ) / ((n : ℝ) + 1) - (((kk n : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) =
        -(1 / ((n : ℝ) + 1)) := by
      field_simp; ring
    rw [this, abs_neg, abs_of_pos (by have := hn1 n; positivity)]
  · intro n
    simp only [ramp_apply]
    have hh := hn1 n
    have e1 : (((n + 1 : ℕ) : ℝ)) * ((((kk n : ℕ) : ℝ) + 1) / ((n : ℝ) + 1)) - (kk n : ℝ) = 1 := by
      push_cast; field_simp; ring
    have e2 : (((n + 1 : ℕ) : ℝ)) * (((kk n : ℕ) : ℝ) / ((n : ℝ) + 1)) - (kk n : ℝ) = 0 := by
      push_cast; field_simp; ring
    rw [e1, e2]
    norm_num

lemma momentA (t1 t2 : I) : ∃ n0 : ℕ, ∀ n ≥ n0, MomentBound muA 1 2 1 n t1 t2 := by
  refine ⟨max ⌈2 / (t1 : ℝ)⌉₊ ⌈2 / (t2 : ℝ)⌉₊, fun n hn => ?_⟩
  unfold MomentBound
  rw [muA, lintegral_dirac, tent_zero_of t1 n ((le_max_left _ _).trans hn),
    tent_zero_of t2 n ((le_max_right _ _).trans hn)]
  simp

lemma momentB (n : ℕ) (t1 t2 : I) : MomentBound muB 1 1 1 n t1 t2 := by
  unfold MomentBound
  rw [muB, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, Real.rpow_one, one_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _), ramp_abs_sum,
    ENNReal.ofReal_mul (by positivity)]
  rw [smul_eq_mul, ← mul_assoc]
  have : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
  rw [this, cinv n, one_mul]

end OMA.P_mo_39098

open OMA.P_mo_39098 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39098.main) := by
  rintro (h | h)
  · exact notTightA (h muA (fun n => by unfold muA; infer_instance) 1 2 1 (by norm_num)
      (by norm_num) (by norm_num) tightA momentA)
  · exact notTightB (h muB (fun n => inferInstance) 1 1 (by norm_num) (by norm_num) tightB
      ⟨0, fun n _ t1 t2 => momentB n t1 t2⟩)
