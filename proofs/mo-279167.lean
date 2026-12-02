import OMAStatements.S_mo_279167
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

open OMA.S_mo_279167
open Filter Set
open scoped BigOperators Topology

noncomputable section

variable {A : Type*} [Fintype A]

private def tiltMass (p x : A → ℝ) (t : ℝ) : ℝ :=
  ∑ i, tiltedWeight p x t i

private lemma tiltMass_zero (p x : A → ℝ) (hp : ∑ i, p i = 1) :
    tiltMass p x 0 = 1 := by
  simpa [tiltMass, tiltedWeight] using hp

private lemma tiltMass_strictConvex (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hactive : ∃ i, 0 < p i ∧ x i ≠ 0) : StrictConvexOn ℝ univ (tiltMass p x) := by
  obtain ⟨j, hj, hjx⟩ := hactive
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ huv a b ha hb hab
  simp only [smul_eq_mul, tiltMass, tiltedWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  have harg (i : A) :
      -(a * u + b * v) * x i = a * (-u * x i) + b * (-v * x i) := by ring
  have hrearrange (i : A) :
      a * (p i * Real.exp (-u * x i)) + b * (p i * Real.exp (-v * x i)) =
        p i * (a * Real.exp (-u * x i) + b * Real.exp (-v * x i)) := by ring
  simp only [harg, hrearrange]
  refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)) ⟨j, Finset.mem_univ _, ?_⟩
  · simpa only [smul_eq_mul] using
      strictConvexOn_exp.convexOn.2 (mem_univ (-u * x i)) (mem_univ (-v * x i)) ha.le hb.le hab
  · have hne : -u * x j ≠ -v * x j :=
      fun h => huv (neg_injective (mul_right_cancel₀ hjx h))
    exact mul_lt_mul_of_pos_left
      (by simpa only [smul_eq_mul] using
        strictConvexOn_exp.2 (mem_univ (-u * x j)) (mem_univ (-v * x j)) hne ha hb hab) hj

private lemma tiltMass_deriv_zero (p x : A → ℝ) :
    HasDerivAt (tiltMass p x) (-(∑ i, p i * x i)) 0 := by
  have hterm (i : A) :
      HasDerivAt (fun t : ℝ => tiltedWeight p x t i) (-(p i * x i)) 0 := by
    have hlinear := ((hasDerivAt_id (0 : ℝ)).neg.mul_const (x i))
    simpa [tiltedWeight, neg_mul, mul_neg] using (hlinear.exp.const_mul (p i))
  unfold tiltMass
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i

private lemma existsUnique_tilt (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hmean : 0 < ∑ i, p i * x i) (hneg : ∃ i, 0 < p i ∧ x i < 0) :
    ∃! γ : ℝ, 0 < γ ∧ ∑ i, tiltedWeight p x γ i = 1 := by
  change ∃! γ : ℝ, 0 < γ ∧ tiltMass p x γ = 1
  obtain ⟨j, hj, hjx⟩ := hneg
  have hc := tiltMass_strictConvex p x hp ⟨j, hj, hjx.ne⟩
  have hzero := tiltMass_zero p x hs
  have hd := (tiltMass_deriv_zero p x).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (tiltMass p x (0 + t) - tiltMass p x 0) < 0 :=
    hd (IsOpen.mem_nhds isOpen_Iio (neg_lt_zero.mpr hmean))
  have hsmall : ∃ t : ℝ, 0 < t ∧ tiltMass p x t < 1 := by
    have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ tiltMass p x t < 1 := by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hev] with t ht h
      have ht' : 0 < t := ht
      simp only [zero_add, hzero, smul_eq_mul] at h
      exact ⟨ht', sub_neg.mp (neg_of_mul_neg_right h (inv_nonneg.mpr ht'.le))⟩
    exact he.exists
  obtain ⟨u, hu, huF⟩ := hsmall
  obtain ⟨v, hv⟩ := exists_gt (max u (1 / (p j * -x j)))
  have huv := (le_max_left u _).trans_lt hv
  have hvF : 1 < tiltMass p x v := by
    have hcoef : 0 < p j * -x j := mul_pos hj (neg_pos.mpr hjx)
    have hlarge := (div_lt_iff₀ hcoef).mp ((le_max_right u _).trans_lt hv)
    calc
      1 < v * (p j * -x j) := hlarge
      _ = p j * (-v * x j) := by ring
      _ ≤ tiltedWeight p x v j := by
        apply mul_le_mul_of_nonneg_left _ hj.le
        linarith [Real.add_one_le_exp (-v * x j)]
      _ ≤ tiltMass p x v :=
        Finset.single_le_sum (f := tiltedWeight p x v)
          (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le) (Finset.mem_univ j)
  have hcont : Continuous (tiltMass p x) := by
    unfold tiltMass tiltedWeight
    fun_prop
  obtain ⟨γ, hγ, hγF⟩ :=
    intermediate_value_Icc huv.le hcont.continuousOn ⟨huF.le, hvF.le⟩
  refine ⟨γ, ⟨hu.trans_le hγ.1, hγF⟩, ?_⟩
  have hbetween {s t : ℝ} (h₁ : 0 < s) (h₂ : s < t) (ht : tiltMass p x t = 1) :
      tiltMass p x s < 1 := by
    simpa only [hzero, ht, max_self] using
      hc.lt_on_openSegment (mem_univ 0) (mem_univ t) (h₁.trans h₂).ne
        (Ioo_subset_openSegment ⟨h₁, h₂⟩)
  intro t ⟨ht, htF⟩
  rcases lt_trichotomy t γ with h | h | h
  · exact ((hbetween ht h hγF).ne htF).elim
  · exact h
  · exact ((hbetween (hu.trans_le hγ.1) h htF).ne hγF).elim

private lemma tilt_stoppedReward (p x : A → ℝ) (γ : ℝ) (H : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    stoppedReward p x H n a =
      Real.exp (-γ * a) *
        stoppedReward (tiltedWeight p x γ) x (fun d => Real.exp (-γ * d) * H d) n a := by
  have hcancel (y : ℝ) :
      Real.exp (-γ * y) * Real.exp (-γ * -y) = 1 := by
    rw [← Real.exp_add, show -γ * y + -γ * -y = 0 by ring, Real.exp_zero]
  induction n generalizing a with
  | zero =>
      by_cases ha : a < 0
      · simp only [stoppedReward, if_pos ha, ← mul_assoc, hcancel, one_mul]
      · simp [stoppedReward, ha]
  | succ n ih =>
      by_cases ha : a < 0
      · simp only [stoppedReward, if_pos ha, ← mul_assoc, hcancel, one_mul]
      simp only [stoppedReward, if_neg ha, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (a + x i), tiltedWeight]
      rw [show -γ * (a + x i) = -γ * a + -γ * x i by ring, Real.exp_add]
      ring

omit [Fintype A] in
private lemma tiltedWeight_nonneg (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (γ : ℝ) (i : A) :
    0 ≤ tiltedWeight p x γ i :=
  mul_nonneg (hp i) (Real.exp_pos _).le

private lemma tiltedMoment_lt_one (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (γ : ℝ) (hγ : 0 < γ) (hq : ∑ i, tiltedWeight p x γ i = 1)
    (hactive : ∃ i, 0 < p i ∧ x i ≠ 0) :
    exponentialMoment (tiltedWeight p x γ) x (γ / 2) < 1 := by
  have heq : exponentialMoment (tiltedWeight p x γ) x (γ / 2) = tiltMass p x (γ / 2) := by
    unfold exponentialMoment tiltMass tiltedWeight
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← Real.exp_add, show -γ * x i + γ / 2 * x i = -(γ / 2) * x i by ring]
  have hmass : tiltMass p x γ = 1 := hq
  have hc := tiltMass_strictConvex p x hp hactive
  rw [heq]
  simpa only [tiltMass_zero p x hs, hmass, max_self] using
    hc.lt_on_openSegment (mem_univ 0) (mem_univ γ) hγ.ne
      (Ioo_subset_openSegment (show γ / 2 ∈ Ioo 0 γ from ⟨by linarith, by linarith⟩))

private lemma ruinBy_le_one (q x : A → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (n : ℕ) (a : ℝ) : ruinBy q x n a ≤ 1 := by
  induction n generalizing a with
  | zero =>
      by_cases ha : a < 0 <;> simp [ruinBy, stoppedReward, ha]
  | succ n ih =>
      by_cases ha : a < 0
      · simp [ruinBy, stoppedReward, ha]
      calc
        ruinBy q x (n + 1) a = ∑ i, q i * ruinBy q x n (a + x i) := by
          simp only [ruinBy, stoppedReward, if_neg ha]
        _ ≤ ∑ i, q i := by
          exact Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hq i) (ih _))
        _ = 1 := hs

private lemma exponentialMoment_nonneg (q x : A → ℝ) (hq : ∀ i, 0 ≤ q i) (θ : ℝ) :
    0 ≤ exponentialMoment q x θ :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (Real.exp_pos _).le)

private lemma survivalBound (q x : A → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) (a : ℝ) :
    1 - ruinBy q x n a ≤ Real.exp (θ * a) * exponentialMoment q x θ ^ n := by
  have hm := exponentialMoment_nonneg q x hq θ
  induction n generalizing a with
  | zero =>
      by_cases ha : a < 0
      · simp [ruinBy, stoppedReward, ha, (Real.exp_pos _).le]
      · simpa [ruinBy, stoppedReward, ha] using
          Real.one_le_exp_iff.mpr (mul_nonneg hθ (le_of_not_gt ha))
  | succ n ih =>
      by_cases ha : a < 0
      · simpa [ruinBy, stoppedReward, ha] using
          mul_nonneg (Real.exp_pos (θ * a)).le (pow_nonneg hm (n + 1))
      calc
        1 - ruinBy q x (n + 1) a = ∑ i, q i * (1 - ruinBy q x n (a + x i)) := by
          simp only [ruinBy, stoppedReward, if_neg ha, mul_sub, mul_one, Finset.sum_sub_distrib, hs]
        _ ≤ ∑ i, q i * (Real.exp (θ * (a + x i)) * exponentialMoment q x θ ^ n) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih _) (hq i))
        _ = Real.exp (θ * a) * exponentialMoment q x θ ^ (n + 1) := by
          calc
            ∑ i, q i * (Real.exp (θ * (a + x i)) * exponentialMoment q x θ ^ n) =
                ∑ i, (Real.exp (θ * a) * exponentialMoment q x θ ^ n) *
                  (q i * Real.exp (θ * x i)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [mul_add, Real.exp_add]
              ring
            _ = Real.exp (θ * a) * exponentialMoment q x θ ^ (n + 1) := by
              rw [← Finset.mul_sum, pow_succ, mul_assoc]
              rfl

private lemma ruinBy_tendsto_one (q x : A → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (θ : ℝ) (hθ : 0 ≤ θ) (hm : exponentialMoment q x θ < 1) (a : ℝ) :
    Tendsto (fun n => ruinBy q x n a) atTop (𝓝 1) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (exponentialMoment_nonneg q x hq θ) hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n => sub_le_comm.mp (survivalBound q x hq hs θ hθ n a))
    (fun n => ruinBy_le_one q x hq hs n a)
  simpa only [mul_zero, sub_zero] using (hpow.const_mul (Real.exp (θ * a))).const_sub 1

private lemma stoppedReward_bounds (q x : A → ℝ) (hq : ∀ i, 0 ≤ q i)
    {D : ℝ → Prop} (hstep : ∀ a, D a → 0 ≤ a → ∀ i, D (a + x i))
    {H : ℝ → ℝ} {l u : ℝ} (hstop : ∀ a, D a → a < 0 → l ≤ H (-a) ∧ H (-a) ≤ u)
    (n : ℕ) (a : ℝ) (haD : D a) :
    l * ruinBy q x n a ≤ stoppedReward q x H n a ∧
      stoppedReward q x H n a ≤ u * ruinBy q x n a := by
  induction n generalizing a with
  | zero =>
      by_cases ha : a < 0
      · simpa [ruinBy, stoppedReward, ha] using hstop a haD ha
      · simp [ruinBy, stoppedReward, ha]
  | succ n ih =>
      by_cases ha : a < 0
      · simpa [ruinBy, stoppedReward, ha] using hstop a haD ha
      simp only [ruinBy, stoppedReward, if_neg ha, Finset.mul_sum]
      have hnext (i : A) := ih (a + x i) (hstep a haD (le_of_not_gt ha) i)
      constructor
      · apply Finset.sum_le_sum
        intro i _
        rw [mul_left_comm l]
        exact mul_le_mul_of_nonneg_left (hnext i).1 (hq i)
      · apply Finset.sum_le_sum
        intro i _
        rw [mul_left_comm u]
        exact mul_le_mul_of_nonneg_left (hnext i).2 (hq i)

private lemma tilt_ruinProbability (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (γ : ℝ) (hγ : 0 ≤ γ) (hq : ∑ i, tiltedWeight p x γ i = 1) (a : ℝ) :
    ruinProbability p x a =
      Real.exp (-γ * a) *
        (⨆ n : ℕ, stoppedReward (tiltedWeight p x γ) x (fun d => Real.exp (-γ * d)) n a) := by
  let q := tiltedWeight p x γ
  let R (n : ℕ) := stoppedReward q x (fun d => Real.exp (-γ * d)) n a
  have hq₀ := tiltedWeight_nonneg p x hp γ
  have hR : BddAbove (range R) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := stoppedReward_bounds q x hq₀ (D := fun _ => True) (fun _ _ _ _ => trivial)
      (H := fun d => Real.exp (-γ * d)) (l := 0) (u := 1)
      (fun b _ hb => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (neg_nonneg.mpr hb.le))⟩)
      n a trivial
    exact (by simpa only [one_mul] using h.2 : R n ≤ ruinBy q x n a)
      |>.trans (ruinBy_le_one q x hq₀ hq n a)
  have hfin (n : ℕ) : ruinBy p x n a = Real.exp (-γ * a) * R n := by
    simpa only [ruinBy, q, R, mul_one] using tilt_stoppedReward p x γ (fun _ => 1) n a
  change (⨆ n, ruinBy p x n a) = Real.exp (-γ * a) * (⨆ n, R n)
  simp_rw [hfin]
  exact ((OrderIso.mulLeft₀ _ (Real.exp_pos (-γ * a))).map_ciSup hR).symm

private lemma ruinProbability_bounds_from_reward (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (γ : ℝ) (hγ : 0 < γ) (hq : ∑ i, tiltedWeight p x γ i = 1)
    (hactive : ∃ i, 0 < p i ∧ x i ≠ 0) {a l u : ℝ} (hu : 0 ≤ u)
    (hineq : ∀ n : ℕ,
      l * ruinBy (tiltedWeight p x γ) x n a ≤
        stoppedReward (tiltedWeight p x γ) x (fun d => Real.exp (-γ * d)) n a ∧
      stoppedReward (tiltedWeight p x γ) x (fun d => Real.exp (-γ * d)) n a ≤
        u * ruinBy (tiltedWeight p x γ) x n a) :
    Real.exp (-γ * a) * l ≤ ruinProbability p x a ∧
      ruinProbability p x a ≤ Real.exp (-γ * a) * u := by
  rw [tilt_ruinProbability p x hp γ hγ.le hq a]
  let q := tiltedWeight p x γ
  let R (n : ℕ) := stoppedReward q x (fun d => Real.exp (-γ * d)) n a
  have hq₀ := tiltedWeight_nonneg p x hp γ
  have hupper (n : ℕ) : R n ≤ u :=
    (hineq n).2.trans (mul_le_of_le_one_right hu (ruinBy_le_one q x hq₀ hq n a))
  have hbd : BddAbove (range R) := ⟨u, by rintro _ ⟨n, rfl⟩; exact hupper n⟩
  have hlim := ruinBy_tendsto_one q x hq₀ hq (γ / 2) (by linarith)
    (tiltedMoment_lt_one p x hp hp₁ γ hγ hq hactive) a
  have hliml := hlim.const_mul l
  rw [mul_one] at hliml
  have hlower : l ≤ (⨆ n, R n) :=
    le_of_tendsto_of_tendsto' hliml tendsto_const_nhds
      (fun n => (hineq n).1.trans (le_ciSup hbd n))
  exact ⟨mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_left (ciSup_le hupper) (Real.exp_pos _).le⟩

private lemma ruinProbability_exp_bounds (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (γ : ℝ) (hγ : 0 < γ) (hq : ∑ i, tiltedWeight p x γ i = 1)
    (hactive : ∃ i, 0 < p i ∧ x i ≠ 0) (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, -B ≤ x i)
    (a : ℝ) (ha : 0 ≤ a) :
    Real.exp (-γ * (a + B)) ≤ ruinProbability p x a ∧
      ruinProbability p x a ≤ Real.exp (-γ * a) := by
  have hstep (b : ℝ) (_ : -B ≤ b) (hb : 0 ≤ b) (i : A) : -B ≤ b + x i :=
    (hx i).trans (le_add_of_nonneg_left hb)
  have hstop (b : ℝ) (hb : -B ≤ b) (hn : b < 0) :
      Real.exp (-γ * B) ≤ Real.exp (-γ * -b) ∧ Real.exp (-γ * -b) ≤ 1 :=
    ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hγ.le)),
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (neg_nonneg.mpr hn.le))⟩
  have h := ruinProbability_bounds_from_reward p x hp hp₁ γ hγ hq hactive zero_le_one
    (fun n => stoppedReward_bounds (tiltedWeight p x γ) x (tiltedWeight_nonneg p x hp γ)
      hstep hstop n a ((neg_nonpos.mpr hB).trans ha))
  simpa only [mul_one, ← Real.exp_add, ← mul_add] using h

private lemma ruinProbability_log_limit (p x : A → ℝ) (γ B : ℝ)
    (h : ∀ a : ℝ, 0 ≤ a → Real.exp (-γ * (a + B)) ≤ ruinProbability p x a ∧
      ruinProbability p x a ≤ Real.exp (-γ * a)) :
    Tendsto (fun a : ℝ => Real.log (ruinProbability p x a) / a) atTop (𝓝 (-γ)) := by
  have hlo : Tendsto (fun a : ℝ => -γ + (-γ * B) / a) atTop (𝓝 (-γ)) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-γ * B)).const_add (-γ)
  have he : ∀ᶠ a : ℝ in atTop, 0 < a := eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [he] with a ha
    calc
      -γ + (-γ * B) / a = (-γ * (a + B)) / a := by
        rw [mul_add, add_div, mul_div_cancel_right₀ _ ha.ne']
      _ ≤ Real.log (ruinProbability p x a) / a := by
        apply div_le_div_of_nonneg_right _ ha.le
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (h a ha.le).1
  · filter_upwards [he] with a ha
    calc
      Real.log (ruinProbability p x a) / a ≤ (-γ * a) / a := by
        apply div_le_div_of_nonneg_right _ ha.le
        simpa only [Real.log_exp] using
          Real.log_le_log ((Real.exp_pos _).trans_le (h a ha.le).1) (h a ha.le).2
      _ = -γ := mul_div_cancel_right₀ _ ha.ne'

private lemma ruinProbability_lattice (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (x : A → ℤ) (hx : ∀ i, -1 ≤ x i) (γ : ℝ) (hγ : 0 < γ)
    (hq : ∑ i, tiltedWeight p (fun j => (x j : ℝ)) γ i = 1)
    (hactive : ∃ i, 0 < p i ∧ x i ≠ 0) (a : ℤ) (ha : 0 ≤ a) :
    ruinProbability p (fun i => (x i : ℝ)) (a : ℝ) = Real.exp (-γ * ((a : ℝ) + 1)) := by
  let y (i : A) : ℝ := x i
  let D (b : ℝ) := ∃ k : ℤ, -1 ≤ k ∧ (k : ℝ) = b
  have hstep (b : ℝ) (hb : D b) (hn : 0 ≤ b) (i : A) : D (b + y i) := by
    obtain ⟨k, _, rfl⟩ := hb
    have hk : 0 ≤ k := by exact_mod_cast hn
    exact ⟨k + x i, (hx i).trans (le_add_of_nonneg_left hk), Int.cast_add _ _⟩
  have hstop (b : ℝ) (hb : D b) (hn : b < 0) :
      Real.exp (-γ) ≤ Real.exp (-γ * -b) ∧ Real.exp (-γ * -b) ≤ Real.exp (-γ) := by
    obtain ⟨k, hk, rfl⟩ := hb
    have hk' : k < 0 := by exact_mod_cast hn
    obtain rfl : k = -1 := by omega
    norm_num
  have hcast : ∃ i, 0 < p i ∧ y i ≠ 0 := by
    obtain ⟨i, hi, hxi⟩ := hactive
    exact ⟨i, hi, Int.cast_ne_zero.mpr hxi⟩
  have h := ruinProbability_bounds_from_reward p y hp hp₁ γ hγ hq hcast (Real.exp_pos (-γ)).le
    (fun n => stoppedReward_bounds (tiltedWeight p y γ) y (tiltedWeight_nonneg p y hp γ)
      hstep hstop n (a : ℝ) ⟨a, by omega, rfl⟩)
  calc
    ruinProbability p y (a : ℝ) = Real.exp (-γ * (a : ℝ)) * Real.exp (-γ) :=
      le_antisymm h.2 h.1
    _ = Real.exp (-γ * ((a : ℝ) + 1)) := by rw [← Real.exp_add, mul_add, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_279167.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T N hN reserve
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨N t, ht⟩
    · rintro ⟨k, hk⟩
      obtain ⟨t, rfl⟩ := hN k
      exact ⟨t, hk⟩
  · intro A _ p x hp hs hmean hneg
    exact existsUnique_tilt p x hp hs hmean hneg
  · intro A _ p x γ H n a
    exact tilt_stoppedReward p x γ H n a
  · intro A _ p x hp hs γ hγ hq hactive
    exact ⟨tiltedMoment_lt_one p x hp hs γ hγ hq hactive,
      survivalBound (tiltedWeight p x γ) x (tiltedWeight_nonneg p x hp γ) hq
        (γ / 2) (by linarith)⟩
  · intro A _ p x hp γ hγ hq B hB hx a ha
    exact tilt_ruinProbability p x hp γ hγ hq a
  · intro A _ p x hp hs γ hγ hq hactive B hB hx
    have hb := ruinProbability_exp_bounds p x hp hs γ hγ hq hactive B hB hx
    exact ⟨hb, ruinProbability_log_limit p x γ B hb⟩
  · intro A _ p hp hs x hx γ hγ hq hactive a ha
    exact ruinProbability_lattice p hp hs x hx γ hγ hq hactive a ha
