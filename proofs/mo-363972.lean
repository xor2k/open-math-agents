import OMAStatements.S_mo_363972
import Mathlib

namespace MO363972

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- adapted from `gauss_rec` in proofs/mo-299643.lean
/-- The Gaussian moments satisfy the recurrence obtained by differentiating the moment
generating function. -/
private lemma gaussianMomentRec (k : ℕ) :
    moment id (k + 2) (gaussianReal 0 1) = (k + 1 : ℕ) * moment id k (gaussianReal 0 1) := by
  let F := fun t : ℝ => Real.exp (t ^ 2 / 2)
  have hD (t : ℝ) : HasDerivAt F (t * F t) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1 <;> simp [F]
    ring
  have hmg : mgf id (gaussianReal 0 1) = F := by
    simp [F, mgf_id_gaussianReal]
  have hm (s : ℕ) : iteratedDeriv s F 0 = moment id s (gaussianReal 0 1) := by
    rw [← hmg]
    exact iteratedDeriv_mgf_zero (by simp) s
  rw [← hm, ← hm, iteratedDeriv_succ', show deriv F = (fun x : ℝ => x ^ 1) * F by
    funext x
    simp [Pi.mul_apply, (hD x).deriv]]
  rw [iteratedDeriv_mul (by fun_prop) (by dsimp [F]; fun_prop)]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    have hz : iteratedDeriv j (fun x : ℝ => x ^ 1) 0 = 0 := by
      rw [iteratedDeriv_pow]
      rcases j with _ | j
      · simp
      · have hj' : 1 < j + 1 := by omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj', Nat.cast_zero, zero_mul]
    rw [hz, mul_zero, zero_mul]
  · simp

omit [IsProbabilityMeasure P] in
/-- The binomial expansion of a sum of independent variables factors under integration. -/
private lemma addPowers {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g P)
    (hfI : ∀ k : ℕ, Integrable (fun x => f x ^ k) P)
    (hgI : ∀ k : ℕ, Integrable (fun x => g x ^ k) P) (k : ℕ) :
    Integrable (fun x => (f x + g x) ^ k) P ∧
      moment (fun x => f x + g x) k P =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (moment f j P * moment g (k - j) P) := by
  have hInd (j l : ℕ) : IndepFun (fun x => f x ^ j) (fun x => g x ^ l) P :=
    hind.comp (φ := fun x => x ^ j) (ψ := fun x => x ^ l) (by fun_prop) (by fun_prop)
  have hi (j : ℕ) : Integrable
      (fun x => (k.choose j : ℝ) * (f x ^ j * g x ^ (k - j))) P :=
    ((hInd j (k - j)).integrable_mul (hfI j) (hgI (k - j))).const_mul _
  have he (x : Ω) : (f x + g x) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (f x ^ j * g x ^ (k - j)) := by
    rw [add_pow]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  constructor
  · simpa only [he] using integrable_finsetSum _ (fun j _ => hi j)
  · simp only [moment, Pi.pow_apply, he]
    rw [integral_finsetSum _ (fun j _ => hi j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, (hInd j (k - j)).integral_fun_mul_eq_mul_integral
      ((hf.pow_const j).aestronglyMeasurable) ((hg.pow_const (k - j)).aestronglyMeasurable)]

private lemma centeredGaussian {X : Ω → ℝ} (hX : Measurable X)
    (hG : P.map X = gaussianReal 0 1) (a : ℝ) :
    let Y := fun x => a * (X x ^ 2 - 1)
    (∀ k : ℕ, Integrable (fun x => Y x ^ k) P) ∧
      moment Y 1 P = 0 ∧ moment Y 2 P = 2 * a ^ 2 ∧ moment Y 4 P = 60 * a ^ 4 := by
  dsimp only
  let U := fun x => X x ^ 2
  let V := fun x : Ω => (-1 : ℝ)
  have hInt (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) k
  have hU (k : ℕ) : Integrable (fun x => U x ^ k) P := by
    simp only [U, ← pow_mul]
    apply (integrable_map_measure (g := fun x : ℝ => x ^ (2 * k))
      (by fun_prop) hX.aemeasurable).mp
    rw [hG]
    exact hInt _
  have hUV := addPowers (P := P) (f := U) (g := V) (hX.pow_const 2) measurable_const
    (indepFun_const_right U (-1 : ℝ)) hU (fun k => integrable_const ((-1 : ℝ) ^ k))
  have hUeq (k : ℕ) : moment U k P = moment id (2 * k) (gaussianReal 0 1) := by
    simp only [moment, Pi.pow_apply, U, ← pow_mul, id_eq]
    rw [← integral_map (f := fun x : ℝ => x ^ (2 * k)) hX.aemeasurable (by fun_prop), hG]
  have hVeq (k : ℕ) : moment V k P = (-1 : ℝ) ^ k := by
    simp [moment, V, Pi.pow_apply]
  have h0 : moment id 0 (gaussianReal 0 1) = 1 := by simp [moment]
  have h2 : moment id 2 (gaussianReal 0 1) = 1 := by
    simpa [h0] using gaussianMomentRec 0
  have h4 : moment id 4 (gaussianReal 0 1) = 3 := by
    simpa [h2] using gaussianMomentRec 2
  have h6 : moment id 6 (gaussianReal 0 1) = 15 := by
    have h := gaussianMomentRec 4
    norm_num [h4] at h
    exact h
  have h8 : moment id 8 (gaussianReal 0 1) = 105 := by
    have h := gaussianMomentRec 6
    norm_num [h6] at h
    exact h
  have hscale (k : ℕ) : moment (fun x => a * (X x ^ 2 - 1)) k P =
      a ^ k * moment (fun x => U x + V x) k P := by
    simp only [moment, Pi.pow_apply, mul_pow, integral_const_mul, U, V, sub_eq_add_neg]
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · simpa only [mul_pow, U, V, sub_eq_add_neg] using ((hUV k).1.const_mul (a ^ k))
  all_goals rw [hscale, (hUV _).2]
  all_goals norm_num [Finset.sum_range_succ, hUeq, hVeq, h0, h2, h4, h6, h8, Nat.choose] <;> ring

/-- The fourth moment of the centered sum is bounded by fifteen times its variance squared. -/
private lemma sumMoments (Y : ι → Ω → ℝ) (a : ι → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hI : iIndepFun Y P)
    (hpow : ∀ (i : ι) (k : ℕ), Integrable (fun x => Y i x ^ k) P)
    (h1 : ∀ i, moment (Y i) 1 P = 0)
    (h2 : ∀ i, moment (Y i) 2 P = 2 * a i ^ 2)
    (h4 : ∀ i, moment (Y i) 4 P = 60 * a i ^ 4) (s : Finset ι) :
    let Z := fun x => ∑ i ∈ s, Y i x
    (∀ k : ℕ, Integrable (fun x => Z x ^ k) P) ∧
      moment Z 1 P = 0 ∧ moment Z 2 P = 2 * (∑ i ∈ s, a i ^ 2) ∧
      moment Z 4 P ≤ 60 * (∑ i ∈ s, a i ^ 2) ^ 2 := by
  classical
  have hm0 (f : Ω → ℝ) : moment f 0 P = 1 := by simp [moment]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, moment, Pi.pow_apply]
    refine ⟨fun k => integrable_const _, ?_⟩
    norm_num
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    obtain ⟨hsPow, hs1, hs2, hs4⟩ := ih
    let W : Ω → ℝ := fun x => ∑ j ∈ s, Y j x
    have hW : Measurable W := by
      dsimp [W]
      fun_prop
    change moment W 1 P = 0 at hs1
    change moment W 2 P = _ at hs2
    change moment W 4 P ≤ _ at hs4
    have hInd : IndepFun (Y i) W P := by
      have hSum : (∑ j ∈ s, Y j) = W := by
        funext x
        exact Finset.sum_apply x s Y
      rw [← hSum]
      exact (hI.indepFun_finsetSum_of_notMem hY hi).symm
    have hAdd := addPowers (hY i) hW hInd (hpow i) hsPow
    refine ⟨fun k => (hAdd k).1, ?_, ?_, ?_⟩
    · rw [(hAdd 1).2]
      norm_num [Finset.sum_range_succ, hm0, h1 i, hs1]
    · rw [(hAdd 2).2]
      norm_num [Finset.sum_range_succ, Nat.choose, hm0, h1 i, hs1, h2 i, hs2]
      ring
    · rw [(hAdd 4).2]
      norm_num [Finset.sum_range_succ, Nat.choose, hm0, h1 i, hs1, h2 i, hs2, h4 i]
      have hn : 0 ≤ ∑ j ∈ s, a j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      nlinarith [mul_nonneg (sq_nonneg (a i)) hn]

/-- The fourth moment controls the first absolute moment, and centering transfers that
lower bound to the positive part. -/
private lemma oneSidedTail (Z : Ω → ℝ) (hZ : Measurable Z)
    (hpow : ∀ k : ℕ, Integrable (fun x => Z x ^ k) P)
    (h1 : moment Z 1 P = 0) (h2 : moment Z 2 P = 2) (h4 : moment Z 4 P ≤ 60) :
    P.real {x | 1 / 1000 < Z x} > 1 / 1000 := by
  let A : Set Ω := {x | 1 / 1000 < Z x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hZ
  have hZint : Integrable Z P := by simpa using hpow 1
  have habs : Integrable (fun x => |Z x|) P := hZint.abs
  have h2' : (∫ x, Z x ^ 2 ∂P) = 2 := h2
  have h4' : (∫ x, Z x ^ 4 ∂P) ≤ 60 := h4
  have hlow := integral_mono (hpow 2)
    ((habs.const_mul 10).add ((hpow 4).div_const 100)) (fun x => show
      Z x ^ 2 ≤ 10 * |Z x| + Z x ^ 4 / 100 from by
    let t := |Z x|
    have ht : 0 ≤ t := abs_nonneg _
    have hfour : |Z x| ^ 4 = Z x ^ 4 := by
      simp only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
    rw [← sq_abs (Z x), ← hfour]
    change t ^ 2 ≤ 10 * t + t ^ 4 / 100
    by_cases h : t ≤ 10
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr h), pow_nonneg ht 4]
    · have ht' : 10 ≤ t := le_of_not_ge h
      have hs : 100 ≤ t ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs)])
  simp only [Pi.add_apply] at hlow
  rw [integral_add (habs.const_mul 10) ((hpow 4).div_const 100),
    integral_const_mul, integral_div, h2'] at hlow
  have hind : Integrable (A.indicator (fun _ => (32 : ℝ))) P :=
    (integrable_const _).indicator hA
  have hupp := integral_mono (habs.add hZint)
    (((integrable_const (2 * (1 / 1000) : ℝ)).add hind).add ((hpow 2).div_const 32))
    (fun x => show |Z x| + Z x ≤
      2 * (1 / 1000) + A.indicator (fun _ => 32) x + Z x ^ 2 / 32 from by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hpos : 0 ≤ Z x := by
        change (1 / 1000 : ℝ) < Z x at hx
        linarith
      rw [abs_of_nonneg hpos]
      nlinarith [sq_nonneg (Z x - 32)]
    · rw [Set.indicator_of_notMem hx]
      have hle : Z x ≤ 1 / 1000 := le_of_not_gt hx
      by_cases hpos : 0 ≤ Z x
      · rw [abs_of_nonneg hpos]
        nlinarith [sq_nonneg (Z x)]
      · rw [abs_of_neg (lt_of_not_ge hpos)]
        nlinarith [sq_nonneg (Z x)])
  simp only [Pi.add_apply] at hupp
  rw [moment_one] at h1
  have hc : Integrable (fun _ : Ω => (2 * (1 / 1000) : ℝ)) P := integrable_const _
  have hcA : Integrable (fun x => (2 : ℝ) * (1 / 1000) + A.indicator (fun _ => 32) x) P :=
    hc.add hind
  rw [integral_add habs hZint, h1, integral_add hcA ((hpow 2).div_const 32),
    integral_add hc hind, integral_indicator_const _ hA, integral_div, h2'] at hupp
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero] at hupp
  change (1 / 1000 : ℝ) < P.real A
  linarith

private lemma key (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ) (hX : ∀ k, Measurable (X k)) (hI : iIndepFun X P)
    (hG : ∀ k, P.map (X k) = gaussianReal 0 1) :
    P.real {ω | ∑ k, a k * (X k ω) ^ 2 >
          ∑ k, a k + (1 / 1000) * Real.sqrt (∑ k, (a k) ^ 2)} > 1 / 1000 := by
  classical
  let d := Real.sqrt (∑ k, (a k) ^ 2)
  have hpos : 0 < ∑ k, (a k) ^ 2 := by
    let i : Fin n := ⟨0, hn⟩
    exact (pow_pos (ha i) 2).trans_le
      (Finset.single_le_sum (f := fun k : Fin n => (a k) ^ 2)
        (fun k _ => sq_nonneg (a k)) (Finset.mem_univ i))
  have hd : 0 < d := Real.sqrt_pos.2 hpos
  let b := fun k => a k / d
  have hb : (∑ k, b k ^ 2) = 1 := by
    simp only [b, div_pow, ← Finset.sum_div]
    rw [show d ^ 2 = ∑ k, a k ^ 2 from Real.sq_sqrt hpos.le]
    exact div_self hpos.ne'
  let Y := fun (k : Fin n) ω => b k * (X k ω ^ 2 - 1)
  have hY k : Measurable (Y k) := by
    dsimp [Y]
    fun_prop
  have hYI : iIndepFun Y P := by
    exact hI.comp (fun k (t : ℝ) => b k * (t ^ 2 - 1)) (fun k => by fun_prop)
  have hm k := centeredGaussian (hX k) (hG k) (b k)
  obtain ⟨hPow, hZero, hSecond, hFourth⟩ := sumMoments Y b hY hYI
    (fun k => (hm k).1) (fun k => (hm k).2.1) (fun k => (hm k).2.2.1)
    (fun k => (hm k).2.2.2) Finset.univ
  let Z := fun ω => ∑ k, Y k ω
  have hZ : Measurable Z := by
    dsimp [Z]
    fun_prop
  have hSecond' : moment Z 2 P = 2 := by
    simpa only [hb, mul_one] using hSecond
  have hFourth' : moment Z 4 P ≤ 60 := by
    calc
      moment Z 4 P ≤ 60 * (∑ k, b k ^ 2) ^ 2 := hFourth
      _ = 60 := by rw [hb, one_pow, mul_one]
  have hTail := oneSidedTail Z hZ hPow hZero hSecond' hFourth'
  have hEq (ω : Ω) : Z ω =
      ((∑ k, a k * X k ω ^ 2) - ∑ k, a k) / d := by
    simp only [Z, Y, b, div_mul_eq_mul_div, ← Finset.sum_div, mul_sub, mul_one,
      Finset.sum_sub_distrib, sub_div]
  have hEvent : {ω | 1 / 1000 < Z ω} =
      {ω | ∑ k, a k * (X k ω) ^ 2 > ∑ k, a k + (1 / 1000) * d} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hEq, lt_div_iff₀ hd, lt_sub_iff_add_lt, add_comm]
  rwa [hEvent] at hTail

end MO363972

theorem OMA.solution : type_of% @OMA.S_mo_363972.main := by
  refine ⟨1 / 1000, by norm_num, ?_⟩
  intro n hn a ha Ω _ P _ X hX hI hG
  exact MO363972.key n hn a ha Ω P X hX hI hG
