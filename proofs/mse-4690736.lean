import OMAStatements.S_mse_4690736

/-!
Disproof of the conjectured equality between the single-letter product-input
Han–Kobayashi sum rate and the multiletter sum capacity under the two
less-noisy weak-interference hypotheses (`WeakInDirection W` and
`WeakInDirection (swapUsers W)`).

We construct a symmetric binary interference channel `W` with direct weight
`1/4` and cross-interference weight `1/5`. Both `WeakInDirection W` and
`WeakInDirection (swapUsers W)` hold because `1/4` dominates `1/5` strongly
enough to preserve concavity of `H(Y₁) - H(Y₂ | X₂)` in the input law.
The single-letter sum rate attains its maximum `phi (1/4)` at uniform inputs,
whereas at block length `n = 2` with positively correlated first-user inputs
and anti-correlated second-user inputs, the per-use sum rate is
`(409 / 1600) * phi (200 / 409) > phi (1/4)`.
-/

namespace Mse4690736Disproof

open OMA.S_mse_4690736
open scoped BigOperators

/-! ### Counterexample channel -/

noncomputable def W1 (x1 x2 y1 : Bool) : ℝ :=
  (if y1 = x1 then (1 / 4 : ℝ) else 0) +
    (if y1 = x2 then (1 / 5 : ℝ) else 0) + (11 / 40 : ℝ)

noncomputable def W : Channel Bool Bool Bool Bool :=
  fun x y => W1 x.1 x.2 y.1 * W1 x.2 x.1 y.2

lemma swapUsers_W : swapUsers W = W := by
  funext x y
  simp [swapUsers, W, mul_comm]

lemma W1_pos (x1 x2 y1 : Bool) : (0 : ℝ) < W1 x1 x2 y1 := by
  cases x1 <;> cases x2 <;> cases y1 <;> norm_num [W1]

lemma W1_nonneg (x1 x2 y1 : Bool) : (0 : ℝ) ≤ W1 x1 x2 y1 :=
  (W1_pos x1 x2 y1).le

lemma W1_sum (x1 x2 : Bool) : ∑ y1 : Bool, W1 x1 x2 y1 = 1 := by
  cases x1 <;> cases x2 <;> simp [W1] <;> norm_num

lemma isChannel_W : IsChannel W := by
  intro x
  refine ⟨fun y => mul_nonneg (W1_nonneg x.1 x.2 y.1) (W1_nonneg x.2 x.1 y.2), ?_⟩
  simp only [W, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, W1_sum, mul_one, W1_sum]

/-! ### Binary entropy and concavity helpers -/

noncomputable def binEnt (t : ℝ) : ℝ :=
  -(t * Real.log t + (1 - t) * Real.log (1 - t))

lemma binEnt_symm (t : ℝ) : binEnt (1 - t) = binEnt t := by
  simp only [binEnt, sub_sub_cancel]
  ring

lemma hasDerivAt_binEnt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt binEnt (Real.log (1 - t) - Real.log t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr h1
  have hd1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log h0.ne')
  have hd2_inner : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
    (hasDerivAt_id t).const_sub 1
  have hd2_log : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
    (Real.hasDerivAt_log h1t.ne').comp t hd2_inner
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1))) t :=
    hd2_inner.mul hd2_log
  refine (hd1.add hd2).neg.congr_deriv ?_
  field_simp [h0.ne', h1t.ne']
  ring

lemma hasDerivAt_binEnt' {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun x : ℝ => Real.log (1 - x) - Real.log x) (-1 / (t * (1 - t))) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr h1
  have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
    (Real.hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id t).const_sub 1)
  have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log h0.ne'
  refine (hd1.sub hd2).congr_deriv ?_
  field_simp [h0.ne', h1t.ne']
  ring

lemma binEnt_second_bounds {t : ℝ} (hlo : (11 / 40 : ℝ) ≤ t) (hhi : t ≤ 29 / 40) :
    -(1600 / 319 : ℝ) ≤ -1 / (t * (1 - t)) ∧ -1 / (t * (1 - t)) ≤ -4 := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < 1 - t := by linarith
  have hprod_pos : 0 < t * (1 - t) := mul_pos ht0 ht1
  have hprod_le : t * (1 - t) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hprod_ge : (319 / 1600 : ℝ) ≤ t * (1 - t) := by
    nlinarith
  constructor
  · rw [neg_div, neg_le_neg_iff, div_le_iff₀ hprod_pos]
    nlinarith
  · rw [neg_div, neg_le_neg_iff, le_div_iff₀ hprod_pos]
    linarith [show (4 : ℝ) * (t * (1 - t)) ≤ 1 by linarith]

lemma concaveOn_Icc_of_hasDerivAt2_nonpos {a b : ℝ} (_hab : a ≤ b)
    (F F' F'' : ℝ → ℝ)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF'' : ∀ t ∈ Set.Icc a b, F'' t ≤ 0) :
    ConcaveOn ℝ (Set.Icc a b) F := by
  have hAnti : AntitoneOn F' (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hF' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hF'' t (interior_subset ht))
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  simp only [smul_eq_mul]
  have key : ∀ u v c d : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      0 ≤ c → 0 ≤ d → c + d = 1 →
      c * F u + d * F v ≤ F (c * u + d * v) := by
    intro u v c d hu hv huv hc hd hcd
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have : d = 1 := by linarith
      subst this; simp
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · have : c = 1 := by linarith
      subst this; simp
    set z := c * u + d * v
    have huz : u < z := by
      calc u = (c + d) * u := by rw [hcd]; ring
        _ < c * u + d * v := by nlinarith
    have hzy : z < v := by
      calc z = c * u + d * v := rfl
        _ < (c + d) * v := by nlinarith
        _ = v := by rw [hcd]; ring
    have hz_mem : z ∈ Set.Icc a b := (convex_Icc a b) hu hv hc hd hcd
    have hcont1 : ContinuousOn F (Set.Icc u z) :=
      fun t ht => (hF t ⟨le_trans hu.1 ht.1, le_trans ht.2 hz_mem.2⟩).continuousAt.continuousWithinAt
    have hderiv1 : ∀ t ∈ Set.Ioo u z, HasDerivAt F (F' t) t :=
      fun t ht => hF t ⟨le_trans hu.1 ht.1.le, le_trans ht.2.le hz_mem.2⟩
    obtain ⟨c1, hc1_mem, hc1_eq⟩ := exists_hasDerivAt_eq_slope F F' huz hcont1 hderiv1
    have hcont2 : ContinuousOn F (Set.Icc z v) :=
      fun t ht => (hF t ⟨le_trans hz_mem.1 ht.1, le_trans ht.2 hv.2⟩).continuousAt.continuousWithinAt
    have hderiv2 : ∀ t ∈ Set.Ioo z v, HasDerivAt F (F' t) t :=
      fun t ht => hF t ⟨le_trans hz_mem.1 ht.1.le, le_trans ht.2.le hv.2⟩
    obtain ⟨c2, hc2_mem, hc2_eq⟩ := exists_hasDerivAt_eq_slope F F' hzy hcont2 hderiv2
    have hc1_Icc : c1 ∈ Set.Icc a b :=
      ⟨le_trans hu.1 hc1_mem.1.le, le_trans hc1_mem.2.le hz_mem.2⟩
    have hc2_Icc : c2 ∈ Set.Icc a b :=
      ⟨le_trans hz_mem.1 hc2_mem.1.le, le_trans hc2_mem.2.le hv.2⟩
    have hF'_le : F' c2 ≤ F' c1 := hAnti hc1_Icc hc2_Icc (le_trans hc1_mem.2.le hc2_mem.1.le)
    have h1 : F z - F u = F' c1 * (z - u) := by
      have hne : z - u ≠ 0 := sub_ne_zero.mpr huz.ne'
      field_simp [hne] at hc1_eq
      linarith
    have h2 : F v - F z = F' c2 * (v - z) := by
      have hne : v - z ≠ 0 := sub_ne_zero.mpr hzy.ne'
      field_simp [hne] at hc2_eq
      linarith
    have hzu : z - u = d * (v - u) := by
      calc z - u = c * u + d * v - (c + d) * u := by rw [hcd]; ring
        _ = d * (v - u) := by ring
    have hvz : v - z = c * (v - u) := by
      calc v - z = (c + d) * v - (c * u + d * v) := by rw [hcd]; ring
        _ = c * (v - u) := by ring
    have hmul_nonneg : 0 ≤ c * d * (v - u) :=
      mul_nonneg (mul_nonneg hc hd) (sub_pos.mpr huv).le
    have hineq : d * (F v - F z) ≤ c * (F z - F u) := by
      rw [h1, h2, hzu, hvz]
      calc d * (F' c2 * (c * (v - u))) = (c * d * (v - u)) * F' c2 := by ring
        _ ≤ (c * d * (v - u)) * F' c1 := mul_le_mul_of_nonneg_left hF'_le hmul_nonneg
        _ = c * (F' c1 * (d * (v - u))) := by ring
    nlinarith [show (c + d) * F z = F z by rw [hcd, one_mul]]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact key x y α β hx hy hxy hα hβ hαβ
  · simp [show α + β = 1 from hαβ, ← add_mul]
  · have hswap := key y x β α hy hx hyx hβ hα (by linarith)
    rw [add_comm (α * x) (β * y)]
    linarith

lemma ent_split {w a : ℝ} (hw : 0 ≤ w) (ha0 : 0 < a) (ha1 : a < 1) :
    -(w * a * Real.log (w * a) + w * (1 - a) * Real.log (w * (1 - a))) + w * Real.log w =
      w * binEnt a := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp
  · have h1a : 0 < 1 - a := sub_pos.mpr ha1
    rw [Real.log_mul hw_pos.ne' ha0.ne', Real.log_mul hw_pos.ne' h1a.ne']
    simp only [binEnt]
    ring

lemma pushMass_fst {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (law : Ω → ℝ) (f : Ω → A) (g : Ω → B) (x : A) :
    pushMass law f x = ∑ y : B, pushMass law (fun w => (f w, g w)) (x, y) := by
  simp only [pushMass, Prod.mk.injEq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hf : f w = x
  · rw [if_pos hf]
    rw [Finset.sum_eq_single (g w)]
    · simp [hf]
    · intro y _ hy
      simp [hy.symm]
    · intro hm
      exact absurd (Finset.mem_univ (g w)) hm
  · simp [hf]

lemma pushMass_snd {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (law : Ω → ℝ) (f : Ω → A) (g : Ω → B) (y : B) :
    pushMass law g y = ∑ x : A, pushMass law (fun w => (f w, g w)) (x, y) := by
  simp only [pushMass, Prod.mk.injEq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hg : g w = y
  · rw [if_pos hg]
    rw [Finset.sum_eq_single (f w)]
    · simp [hg]
    · intro x _ hx
      simp [hx.symm]
    · intro hm
      exact absurd (Finset.mem_univ (f w)) hm
  · simp [hg]

/-! ### Weak-interference condition -/

noncomputable def fWeak (q0 r : ℝ) : ℝ :=
  binEnt (r / 4 + q0 / 5 + 11 / 40) -
    q0 * binEnt (r / 5 + 21 / 40) -
    (1 - q0) * binEnt (r / 5 + 11 / 40)

lemma concaveOn_fWeak {q0 : ℝ} (hq0 : q0 ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fWeak q0) := by
  let F' : ℝ → ℝ := fun r =>
    (1 / 4 : ℝ) * (Real.log (1 - (r / 4 + q0 / 5 + 11 / 40)) - Real.log (r / 4 + q0 / 5 + 11 / 40)) -
    q0 * (1 / 5 : ℝ) * (Real.log (1 - (r / 5 + 21 / 40)) - Real.log (r / 5 + 21 / 40)) -
    (1 - q0) * (1 / 5 : ℝ) * (Real.log (1 - (r / 5 + 11 / 40)) - Real.log (r / 5 + 11 / 40))
  let F'' : ℝ → ℝ := fun r =>
    (1 / 16 : ℝ) * (-1 / ((r / 4 + q0 / 5 + 11 / 40) * (1 - (r / 4 + q0 / 5 + 11 / 40)))) -
    q0 * (1 / 25 : ℝ) * (-1 / ((r / 5 + 21 / 40) * (1 - (r / 5 + 21 / 40)))) -
    (1 - q0) * (1 / 25 : ℝ) * (-1 / ((r / 5 + 11 / 40) * (1 - (r / 5 + 11 / 40))))
  refine concaveOn_Icc_of_hasDerivAt2_nonpos (by norm_num) (fWeak q0) F' F'' ?_ ?_ ?_
  · intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have hq0_0 : 0 ≤ q0 := hq0.1
    have hq0_1 : q0 ≤ 1 := hq0.2
    have ha1 : HasDerivAt (fun x : ℝ => x / 4 + q0 / 5 + 11 / 40) (1 / 4) r := by
      simpa using ((hasDerivAt_id r).div_const 4).add_const (q0 / 5 + 11 / 40)
    have ha2 : HasDerivAt (fun x : ℝ => x / 5 + 21 / 40) (1 / 5) r := by
      simpa using ((hasDerivAt_id r).div_const 5).add_const (21 / 40 : ℝ)
    have ha3 : HasDerivAt (fun x : ℝ => x / 5 + 11 / 40) (1 / 5) r := by
      simpa using ((hasDerivAt_id r).div_const 5).add_const (11 / 40 : ℝ)
    have hd1 := (hasDerivAt_binEnt (by linarith) (by linarith)).comp r ha1
    have hd2 := (hasDerivAt_binEnt (by linarith) (by linarith)).comp r ha2
    have hd3 := (hasDerivAt_binEnt (by linarith) (by linarith)).comp r ha3
    refine ((hd1.sub (hd2.const_mul q0)).sub (hd3.const_mul (1 - q0))).congr_deriv ?_
    simp only [F']
    ring
  · intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have hq0_0 : 0 ≤ q0 := hq0.1
    have hq0_1 : q0 ≤ 1 := hq0.2
    have ha1 : HasDerivAt (fun x : ℝ => x / 4 + q0 / 5 + 11 / 40) (1 / 4) r := by
      simpa using ((hasDerivAt_id r).div_const 4).add_const (q0 / 5 + 11 / 40)
    have ha2 : HasDerivAt (fun x : ℝ => x / 5 + 21 / 40) (1 / 5) r := by
      simpa using ((hasDerivAt_id r).div_const 5).add_const (21 / 40 : ℝ)
    have ha3 : HasDerivAt (fun x : ℝ => x / 5 + 11 / 40) (1 / 5) r := by
      simpa using ((hasDerivAt_id r).div_const 5).add_const (11 / 40 : ℝ)
    have hd1 := ((hasDerivAt_binEnt' (by linarith) (by linarith)).comp r ha1).const_mul (1 / 4 : ℝ)
    have hd2 := ((hasDerivAt_binEnt' (by linarith) (by linarith)).comp r ha2).const_mul (q0 * (1 / 5 : ℝ))
    have hd3 := ((hasDerivAt_binEnt' (by linarith) (by linarith)).comp r ha3).const_mul ((1 - q0) * (1 / 5 : ℝ))
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    simp only [F'']
    ring
  · intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have hq0_0 : 0 ≤ q0 := hq0.1
    have hq0_1 : q0 ≤ 1 := hq0.2
    have hb1 := (binEnt_second_bounds (t := r / 4 + q0 / 5 + 11 / 40) (by linarith) (by linarith)).2
    have hb2 := (binEnt_second_bounds (t := r / 5 + 21 / 40) (by linarith) (by linarith)).1
    have hb3 := (binEnt_second_bounds (t := r / 5 + 11 / 40) (by linarith) (by linarith)).1
    simp only [F'']
    nlinarith

lemma weakInDirection_W : WeakInDirection W := by
  intro m p q hp hq
  dsimp only
  let law : (Fin m × Bool) × (Bool × (Bool × Bool)) → ℝ :=
    fun z => p z.1 * q z.2.1 * W (z.1.2, z.2.1) z.2.2
  let q0 : ℝ := q false
  have hq_sum : q false + q true = 1 := by
    have h := hq.2
    rw [Fintype.sum_bool] at h
    linarith
  have hq0_mem : q0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1 false, by linarith [hq.1 true]⟩
  have hq_true : q true = 1 - q0 := by linarith
  let w : Fin m → ℝ := fun u => p (u, false) + p (u, true)
  let r : Fin m → ℝ := fun u => if w u = 0 then 0 else p (u, false) / w u
  have hw_nn : ∀ u, 0 ≤ w u := fun u => add_nonneg (hp.1 (u, false)) (hp.1 (u, true))
  have hw_sum : ∑ u : Fin m, w u = 1 := by
    have h := hp.2
    rw [Fintype.sum_prod_type] at h
    simpa [w, Fintype.sum_bool, add_comm] using h
  have hr_mem : ∀ u, r u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    by_cases hwu : w u = 0
    · simp [r, hwu]
    · have hwu_pos : 0 < w u := lt_of_le_of_ne (hw_nn u) (Ne.symm hwu)
      have hp0 := hp.1 (u, false)
      have hp1 := hp.1 (u, true)
      simp only [r, hwu, ↓reduceIte, Set.mem_Icc]
      refine ⟨div_nonneg hp0 hwu_pos.le, ?_⟩
      rw [div_le_one hwu_pos]
      dsimp [w]
      linarith
  have hwr0 : ∀ u, w u * r u = p (u, false) := by
    intro u
    by_cases hwu : w u = 0
    · have hp0 : p (u, false) = 0 := by
        have h1 := hp.1 (u, false)
        have h2 := hp.1 (u, true)
        dsimp [w] at hwu
        linarith
      simp [r, hwu, hp0]
    · simp [r, hwu, mul_div_cancel₀]
  have hwr1 : ∀ u, w u * (1 - r u) = p (u, true) := by
    intro u
    have h := hwr0 u
    dsimp [w] at h ⊢
    linarith
  let rbar : ℝ := ∑ u : Fin m, w u * r u
  have hrbar_mem : rbar ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (hr_mem u).1, ?_⟩
    calc
      rbar = ∑ u : Fin m, w u * r u := rfl
      _ ≤ ∑ u : Fin m, w u * 1 := Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (hr_mem u).2 (hw_nn u)
      _ = 1 := by simp [hw_sum]
  have hsum_eq_u : ∀ (u : Fin m) (F : Fin m → ℝ),
      (∑ a : Fin m, if a = u then F a else 0) = F u := by
    intro u F
    rw [Finset.sum_eq_single u]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hmem
      exact absurd (Finset.mem_univ u) hmem
  -- 1. pushMass U
  have hpm_U : ∀ u : Fin m, pushMass law (fun z => z.1.1) u = w u := by
    intro u
    simp only [pushMass, law, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin m,
        ∑ x1 : Bool, ∑ x2 : Bool, ∑ y1 : Bool, ∑ y2 : Bool,
          (if a = u then p (a, x1) * q x2 * W (x1, x2) (y1, y2) else 0) =
        if a = u then w a else 0 := by
      intro a
      by_cases ha : a = u
      · subst ha
        simp only [↓reduceIte]
        have hW : ∀ x1 x2 : Bool, ∑ y1 : Bool, ∑ y2 : Bool, W (x1, x2) (y1, y2) = 1 := by
          intro x1 x2
          have hch := isChannel_W (x1, x2)
          simpa [Fintype.sum_prod_type] using hch.2
        have hW1 : ∀ x1 x2 : Bool,
            ∑ y1 : Bool, ∑ y2 : Bool, p (a, x1) * q x2 * W (x1, x2) (y1, y2) = p (a, x1) * q x2 := by
          intro x1 x2
          simp_rw [← Finset.mul_sum]
          rw [hW x1 x2, mul_one]
        simp_rw [hW1, ← Finset.mul_sum, hq.2, mul_one]
        simp [w, add_comm]
      · simp [ha]
    simp_rw [hinner]
    exact hsum_eq_u u w
  -- 2. pushMass (U, Y1)
  have hpm_UY1 : ∀ u : Fin m, ∀ y1 : Bool,
      pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y1) =
        w u * (if y1 = false then (r u / 4 + q0 / 5 + 11 / 40)
               else 1 - (r u / 4 + q0 / 5 + 11 / 40)) := by
    intro u y1
    simp only [pushMass, law, Fintype.sum_prod_type]
    have hsum_a : ∀ a : Fin m,
        ∑ x1 : Bool, ∑ x2 : Bool, ∑ y1' : Bool, ∑ y2' : Bool,
          (if (a, y1') = (u, y1) then p (a, x1) * q x2 * W (x1, x2) (y1', y2') else 0) =
        if a = u then ∑ x1 : Bool, ∑ x2 : Bool, p (a, x1) * q x2 * W1 x1 x2 y1 else 0 := by
      intro a
      by_cases ha : a = u
      · subst ha
        simp only [Prod.mk.injEq, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
        have hy : ∑ y1' : Bool, ∑ y2' : Bool,
            (if y1' = y1 then p (a, x1) * q x2 * W (x1, x2) (y1', y2') else 0) =
            ∑ y2' : Bool, p (a, x1) * q x2 * W (x1, x2) (y1, y2') := by
          rw [Finset.sum_eq_single y1]
          · simp
          · intro y1' _ hy1'
            simp [hy1']
          · intro hm
            exact absurd (Finset.mem_univ y1) hm
        rw [hy]
        simp only [W, mul_assoc, ← Finset.mul_sum, W1_sum, mul_one]
      · simp [ha]
    simp_rw [hsum_a]
    rw [hsum_eq_u u (fun a => ∑ x1 : Bool, ∑ x2 : Bool, p (a, x1) * q x2 * W1 x1 x2 y1)]
    cases y1 <;> simp [W1, ← hwr0 u, ← hwr1 u, hq_true] <;> dsimp [q0] <;> ring
  -- 3. pushMass Y1
  have hpm_Y1 : ∀ y1 : Bool,
      pushMass law (fun z => z.2.2.1) y1 =
        if y1 = false then (rbar / 4 + q0 / 5 + 11 / 40)
        else 1 - (rbar / 4 + q0 / 5 + 11 / 40) := by
    intro y1
    rw [pushMass_snd law (fun z => z.1.1) (fun z => z.2.2.1) y1]
    simp_rw [hpm_UY1]
    cases y1
    · simp only [↓reduceIte]
      have hterm : ∀ u : Fin m, w u * (r u / 4 + q0 / 5 + 11 / 40) =
          (w u * r u) / 4 + w u * (q0 / 5 + 11 / 40) := fun u => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hw_sum]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hterm : ∀ u : Fin m, w u * (1 - (r u / 4 + q0 / 5 + 11 / 40)) =
          w u * (1 - (q0 / 5 + 11 / 40)) - (w u * r u) / 4 := fun u => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hw_sum]
      ring
  -- 4. pushMass (U, Y2, X2)
  have hpm_UY2X2 : ∀ u : Fin m, ∀ y2 x2 : Bool,
      pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2) =
        w u * q x2 *
          (if y2 = false then (r u / 5 + (if x2 = false then (21 / 40 : ℝ) else 11 / 40))
           else 1 - (r u / 5 + (if x2 = false then (21 / 40 : ℝ) else 11 / 40))) := by
    intro u y2 x2
    simp only [pushMass, law, Fintype.sum_prod_type]
    have hsum_a : ∀ a : Fin m,
        ∑ x1 : Bool, ∑ x2' : Bool, ∑ y1' : Bool, ∑ y2' : Bool,
          (if (a, y2', x2') = (u, y2, x2) then p (a, x1) * q x2' * W (x1, x2') (y1', y2') else 0) =
        if a = u then ∑ x1 : Bool, p (a, x1) * q x2 * W1 x2 x1 y2 else 0 := by
      intro a
      by_cases ha : a = u
      · subst ha
        simp only [Prod.mk.injEq, true_and]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single x2]
        · rw [Finset.sum_comm]
          rw [Finset.sum_eq_single y2]
          · simp only [W, true_and, ↓reduceIte]
            have hfac : ∑ y1' : Bool, p (a, x1) * q x2 * (W1 x1 x2 y1' * W1 x2 x1 y2) =
                p (a, x1) * q x2 * W1 x2 x1 y2 * ∑ y1' : Bool, W1 x1 x2 y1' := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y1' _ => by ring
            rw [hfac, W1_sum, mul_one]
          · intro y2' _ hy2'
            simp [hy2']
          · intro hm
            exact absurd (Finset.mem_univ y2) hm
        · intro x2' _ hx2'
          simp [hx2']
        · intro hm
          exact absurd (Finset.mem_univ x2) hm
      · simp [ha]
    simp_rw [hsum_a]
    rw [hsum_eq_u u (fun a => ∑ x1 : Bool, p (a, x1) * q x2 * W1 x2 x1 y2)]
    cases x2 <;> cases y2 <;> simp [W1, ← hwr0 u, ← hwr1 u] <;> ring
  -- 5. pushMass (Y2, X2)
  have hpm_Y2X2 : ∀ y2 x2 : Bool,
      pushMass law (fun z => (z.2.2.2, z.2.1)) (y2, x2) =
        q x2 *
          (if y2 = false then (rbar / 5 + (if x2 = false then (21 / 40 : ℝ) else 11 / 40))
           else 1 - (rbar / 5 + (if x2 = false then (21 / 40 : ℝ) else 11 / 40))) := by
    intro y2 x2
    rw [pushMass_snd law (fun z => z.1.1) (fun z => (z.2.2.2, z.2.1)) (y2, x2)]
    simp_rw [hpm_UY2X2]
    cases x2 <;> cases y2
    · simp only [↓reduceIte]
      have : ∀ u : Fin m, w u * q false * (r u / 5 + 21 / 40) =
          q false * ((w u * r u) / 5 + w u * (21 / 40)) := fun u => by ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
        hw_sum]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have : ∀ u : Fin m, w u * q false * (1 - (r u / 5 + 21 / 40)) =
          q false * (w u * (1 - 21 / 40) - (w u * r u) / 5) := fun u => by ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
        hw_sum]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have : ∀ u : Fin m, w u * q true * (r u / 5 + 11 / 40) =
          q true * ((w u * r u) / 5 + w u * (11 / 40)) := fun u => by ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
        hw_sum]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have : ∀ u : Fin m, w u * q true * (1 - (r u / 5 + 11 / 40)) =
          q true * (w u * (1 - 11 / 40) - (w u * r u) / 5) := fun u => by ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
        hw_sum]
      ring
  -- 6. pushMass (U, X2)
  have hpm_UX2 : ∀ u : Fin m, ∀ x2 : Bool,
      pushMass law (fun z => (z.1.1, z.2.1)) (u, x2) = w u * q x2 := by
    intro u x2
    have h := pushMass_fst law (fun z => (z.1.1, z.2.1)) (fun z => z.2.2.2) (u, x2)
    have h' : pushMass law (fun z => ((z.1.1, z.2.1), z.2.2.2)) ((u, x2), false) +
        pushMass law (fun z => ((z.1.1, z.2.1), z.2.2.2)) ((u, x2), true) =
        pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, false, x2) +
        pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, true, x2) := by
      simp only [pushMass, Prod.mk.injEq]
      congr 1 <;> refine Finset.sum_congr rfl fun z _ => by
        simp only [and_assoc, and_comm, and_left_comm]
    rw [h, Fintype.sum_bool, add_comm, h', hpm_UY2X2, hpm_UY2X2]
    simp only [↓reduceIte, Bool.true_eq_false]
    ring
  -- 7. pushMass X2
  have hpm_X2 : ∀ x2 : Bool, pushMass law (fun z => z.2.1) x2 = q x2 := by
    intro x2
    rw [pushMass_snd law (fun z => z.1.1) (fun z => z.2.1) x2]
    simp_rw [hpm_UX2, ← Finset.sum_mul, hw_sum, one_mul]
  -- Evaluate mutualInfo law U Y1
  have hMI1 : mutualInfo law (fun z => z.1.1) (fun z => z.2.2.1) =
      binEnt (rbar / 4 + q0 / 5 + 11 / 40) -
        ∑ u : Fin m, w u * binEnt (r u / 4 + q0 / 5 + 11 / 40) := by
    simp only [mutualInfo, entropy]
    rw [Fintype.sum_prod_type]
    have hY1_ent : -(∑ y1 : Bool, pushMass law (fun z => z.2.2.1) y1 *
        Real.log (pushMass law (fun z => z.2.2.1) y1)) =
        binEnt (rbar / 4 + q0 / 5 + 11 / 40) := by
      rw [Fintype.sum_bool]
      simp_rw [hpm_Y1]
      simp only [Bool.true_eq_false, ↓reduceIte, binEnt]
      ring
    have hU_ent : -(∑ u : Fin m, pushMass law (fun z => z.1.1) u *
        Real.log (pushMass law (fun z => z.1.1) u)) =
        -(∑ u : Fin m, w u * Real.log (w u)) := by
      simp_rw [hpm_U]
    have hUY1_ent : -(∑ u : Fin m, ∑ y1 : Bool,
        pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y1) *
        Real.log (pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y1))) +
        ∑ u : Fin m, w u * Real.log (w u) =
        ∑ u : Fin m, w u * binEnt (r u / 4 + q0 / 5 + 11 / 40) := by
      have : ∀ u : Fin m,
          -(∑ y1 : Bool, pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y1) *
            Real.log (pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y1))) +
            w u * Real.log (w u) =
          w u * binEnt (r u / 4 + q0 / 5 + 11 / 40) := by
        intro u
        rw [Fintype.sum_bool]
        simp_rw [hpm_UY1]
        simp only [Bool.true_eq_false, ↓reduceIte]
        have hr0 := (hr_mem u).1
        have hr1 := (hr_mem u).2
        have ha0 : (0 : ℝ) < r u / 4 + q0 / 5 + 11 / 40 := by linarith [hq0_mem.1]
        have ha1 : r u / 4 + q0 / 5 + 11 / 40 < 1 := by linarith [hq0_mem.2]
        have hs := ent_split (hw_nn u) ha0 ha1
        linarith
      calc
        -(∑ u : Fin m, ∑ y1 : Bool,
            pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y1) *
            Real.log (pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y1))) +
            ∑ u : Fin m, w u * Real.log (w u)
          = ∑ u : Fin m, (-(∑ y1 : Bool, pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y1) *
              Real.log (pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y1))) +
              w u * Real.log (w u)) := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ u : Fin m, w u * binEnt (r u / 4 + q0 / 5 + 11 / 40) :=
            Finset.sum_congr rfl fun u _ => this u
    linarith
  -- Evaluate mutualInfoGiven law U Y2 X2
  have hMI2 : mutualInfoGiven law (fun z => z.1.1) (fun z => z.2.2.2) (fun z => z.2.1) =
      (q0 * binEnt (rbar / 5 + 21 / 40) + (1 - q0) * binEnt (rbar / 5 + 11 / 40)) -
        ∑ u : Fin m, w u * (q0 * binEnt (r u / 5 + 21 / 40) + (1 - q0) * binEnt (r u / 5 + 11 / 40)) := by
    simp only [mutualInfoGiven, entropy]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hUY2X2_sum :
        ∑ u : Fin m, ∑ yx : Bool × Bool,
          pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, yx) *
          Real.log (pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, yx)) =
        ∑ u : Fin m, ∑ x2 : Bool, ∑ y2 : Bool,
          pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2) *
          Real.log (pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hY2X2_diff :
        -(∑ y2 : Bool, ∑ x2 : Bool,
            pushMass law (fun z => (z.2.2.2, z.2.1)) (y2, x2) *
            Real.log (pushMass law (fun z => (z.2.2.2, z.2.1)) (y2, x2))) -
          (-(∑ x2 : Bool, pushMass law (fun z => z.2.1) x2 *
            Real.log (pushMass law (fun z => z.2.1) x2))) =
        q0 * binEnt (rbar / 5 + 21 / 40) + (1 - q0) * binEnt (rbar / 5 + 11 / 40) := by
      rw [Finset.sum_comm, Fintype.sum_bool, Fintype.sum_bool]
      simp_rw [hpm_Y2X2, hpm_X2, Fintype.sum_bool]
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hsplit_t := ent_split (hq.1 true) (a := rbar / 5 + 11 / 40)
        (by linarith [hrbar_mem.1]) (by linarith [hrbar_mem.2])
      have hsplit_f := ent_split (hq.1 false) (a := rbar / 5 + 21 / 40)
        (by linarith [hrbar_mem.1]) (by linarith [hrbar_mem.2])
      rw [hq_true] at hsplit_t ⊢
      change _ at hsplit_t hsplit_f
      dsimp [q0] at hsplit_t hsplit_f ⊢
      linarith
    have hUY2X2_diff :
        -(∑ u : Fin m, ∑ x2 : Bool,
            pushMass law (fun z => (z.1.1, z.2.1)) (u, x2) *
            Real.log (pushMass law (fun z => (z.1.1, z.2.1)) (u, x2))) -
          (-(∑ u : Fin m, ∑ x2 : Bool, ∑ y2 : Bool,
            pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2) *
            Real.log (pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2)))) =
        -(∑ u : Fin m, w u * (q0 * binEnt (r u / 5 + 21 / 40) + (1 - q0) * binEnt (r u / 5 + 11 / 40))) := by
      have hterm : ∀ u : Fin m,
          -(∑ x2 : Bool,
              pushMass law (fun z => (z.1.1, z.2.1)) (u, x2) *
              Real.log (pushMass law (fun z => (z.1.1, z.2.1)) (u, x2))) +
            (∑ x2 : Bool, ∑ y2 : Bool,
              pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2) *
              Real.log (pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2))) =
          -(w u * (q0 * binEnt (r u / 5 + 21 / 40) + (1 - q0) * binEnt (r u / 5 + 11 / 40))) := by
        intro u
        rw [Fintype.sum_bool, Fintype.sum_bool]
        simp_rw [hpm_UX2, hpm_UY2X2, Fintype.sum_bool]
        simp only [Bool.true_eq_false, ↓reduceIte]
        have hst := ent_split (mul_nonneg (hw_nn u) (hq.1 true)) (a := r u / 5 + 11 / 40)
          (by linarith [(hr_mem u).1]) (by linarith [(hr_mem u).2])
        have hsf := ent_split (mul_nonneg (hw_nn u) (hq.1 false)) (a := r u / 5 + 21 / 40)
          (by linarith [(hr_mem u).1]) (by linarith [(hr_mem u).2])
        rw [hq_true] at hst ⊢
        dsimp [q0] at hst hsf ⊢
        linarith
      calc
        -(∑ u : Fin m, ∑ x2 : Bool,
            pushMass law (fun z => (z.1.1, z.2.1)) (u, x2) *
            Real.log (pushMass law (fun z => (z.1.1, z.2.1)) (u, x2))) -
          (-(∑ u : Fin m, ∑ x2 : Bool, ∑ y2 : Bool,
            pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2) *
            Real.log (pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2))))
          = ∑ u : Fin m, (-(∑ x2 : Bool,
              pushMass law (fun z => (z.1.1, z.2.1)) (u, x2) *
              Real.log (pushMass law (fun z => (z.1.1, z.2.1)) (u, x2))) +
            (∑ x2 : Bool, ∑ y2 : Bool,
              pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2) *
              Real.log (pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y2, x2)))) := by
              rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ u : Fin m, -(w u * (q0 * binEnt (r u / 5 + 21 / 40) + (1 - q0) * binEnt (r u / 5 + 11 / 40))) :=
            Finset.sum_congr rfl fun u _ => hterm u
        _ = -(∑ u : Fin m, w u * (q0 * binEnt (r u / 5 + 21 / 40) + (1 - q0) * binEnt (r u / 5 + 11 / 40))) :=
            by rw [Finset.sum_neg_distrib]
    rw [hUY2X2_sum]
    linarith
  have hconc := (concaveOn_fWeak hq0_mem).le_map_sum
    (fun u _ => hw_nn u) hw_sum (fun u _ => hr_mem u)
  change ∑ u : Fin m, w u • fWeak q0 (r u) ≤ fWeak q0 (∑ u : Fin m, w u • r u) at hconc
  simp only [smul_eq_mul] at hconc
  have hlhs : ∑ u : Fin m, w u * fWeak q0 (r u) =
      (∑ u : Fin m, w u * binEnt (r u / 4 + q0 / 5 + 11 / 40)) -
      (∑ u : Fin m, w u * (q0 * binEnt (r u / 5 + 21 / 40) + (1 - q0) * binEnt (r u / 5 + 11 / 40))) := by
    simp only [fWeak]
    have : ∀ u : Fin m, w u * (binEnt (r u / 4 + q0 / 5 + 11 / 40) -
        q0 * binEnt (r u / 5 + 21 / 40) - (1 - q0) * binEnt (r u / 5 + 11 / 40)) =
        w u * binEnt (r u / 4 + q0 / 5 + 11 / 40) -
        w u * (q0 * binEnt (r u / 5 + 21 / 40) + (1 - q0) * binEnt (r u / 5 + 11 / 40)) :=
      fun u => by ring
    simp_rw [this, Finset.sum_sub_distrib]
  change ∑ u : Fin m, w u * fWeak q0 (r u) ≤ fWeak q0 rbar at hconc
  rw [hlhs] at hconc
  dsimp only [fWeak] at hconc
  rw [hMI1, hMI2]
  linarith

lemma weakInDirection_swap_W : WeakInDirection (swapUsers W) := by
  rw [swapUsers_W]
  exact weakInDirection_W

/-! ### Single-letter Han-Kobayashi upper bound -/

noncomputable def phi (x : ℝ) : ℝ :=
  (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)

noncomputable def I1 (r s : ℝ) : ℝ :=
  binEnt (r / 4 + s / 5 + 11 / 40) -
    r * binEnt (s / 5 + 21 / 40) -
    (1 - r) * binEnt (s / 5 + 11 / 40)

noncomputable def gRate (r s : ℝ) : ℝ :=
  I1 r s + I1 s r

lemma rateSum_eq_gRate {p q : Bool → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    rateSum W p q = gRate (p false) (q false) := by
  dsimp only [rateSum]
  let law : (Bool × Bool) × (Bool × Bool) → ℝ := fun z => p z.1.1 * q z.1.2 * W z.1 z.2
  have hp_sum : p false + p true = 1 := by
    have h := hp.2; rw [Fintype.sum_bool] at h; linarith
  have hq_sum : q false + q true = 1 := by
    have h := hq.2; rw [Fintype.sum_bool] at h; linarith
  have hp_t : p true = 1 - p false := by linarith
  have hq_t : q true = 1 - q false := by linarith
  let r : ℝ := p false
  let s : ℝ := q false
  have hpm_X1 : ∀ x1 : Bool, pushMass law (fun z => z.1.1) x1 = p x1 := by
    intro x1
    simp only [pushMass, law, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x1]
    · simp only [↓reduceIte]
      have hW : ∀ x2 : Bool, ∑ y1 : Bool, ∑ y2 : Bool, W (x1, x2) (y1, y2) = 1 := by
        intro x2
        have hch := isChannel_W (x1, x2)
        simpa [Fintype.sum_prod_type] using hch.2
      have hW1 : ∀ x2 : Bool,
          ∑ y1 : Bool, ∑ y2 : Bool, p x1 * q x2 * W (x1, x2) (y1, y2) = p x1 * q x2 := by
        intro x2
        simp_rw [← Finset.mul_sum]
        rw [hW x2, mul_one]
      simp_rw [hW1, ← Finset.mul_sum, hq.2, mul_one]
    · intro x1' _ hx1'
      simp [hx1']
    · intro hm
      exact absurd (Finset.mem_univ x1) hm
  have hpm_X1Y1 : ∀ x1 y1 : Bool,
      pushMass law (fun z => (z.1.1, z.2.1)) (x1, y1) =
        p x1 * (if y1 = false then (s / 5 + (if x1 = false then (21 / 40 : ℝ) else 11 / 40))
                else 1 - (s / 5 + (if x1 = false then (21 / 40 : ℝ) else 11 / 40))) := by
    intro x1 y1
    simp only [pushMass, law, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x1]
    · have hinner : ∀ x2 : Bool, ∑ y1' : Bool, ∑ y2' : Bool,
          (if (x1, y1') = (x1, y1) then p x1 * q x2 * W (x1, x2) (y1', y2') else 0) =
          p x1 * q x2 * W1 x1 x2 y1 := by
        intro x2
        rw [Finset.sum_eq_single y1]
        · simp only [↓reduceIte, W, mul_assoc, ← Finset.mul_sum, W1_sum, mul_one]
        · intro y1' _ hy1'
          simp [hy1']
        · intro hm
          exact absurd (Finset.mem_univ y1) hm
      simp_rw [hinner]
      cases x1 <;> cases y1 <;> simp [W1, hq_t] <;> dsimp [s] <;> ring
    · intro x1' _ hx1'
      simp [hx1']
    · intro hm
      exact absurd (Finset.mem_univ x1) hm
  have hpm_Y1 : ∀ y1 : Bool,
      pushMass law (fun z => z.2.1) y1 =
        if y1 = false then (r / 4 + s / 5 + 11 / 40) else 1 - (r / 4 + s / 5 + 11 / 40) := by
    intro y1
    rw [pushMass_snd law (fun z => z.1.1) (fun z => z.2.1) y1, Fintype.sum_bool]
    simp_rw [hpm_X1Y1]
    rw [hp_t]
    cases y1 <;> simp only [Bool.true_eq_false, ↓reduceIte] <;> dsimp [r, s] <;> ring
  have hMI1 : mutualInfo law (fun z => z.1.1) (fun z => z.2.1) = I1 r s := by
    simp only [mutualInfo, entropy, Fintype.sum_prod_type]
    have hY1 : -(∑ y1 : Bool, pushMass law (fun z => z.2.1) y1 *
        Real.log (pushMass law (fun z => z.2.1) y1)) =
        binEnt (r / 4 + s / 5 + 11 / 40) := by
      rw [Fintype.sum_bool]
      simp_rw [hpm_Y1]
      simp only [Bool.true_eq_false, ↓reduceIte, binEnt]
      ring
    have hX1 : -(∑ x1 : Bool, pushMass law (fun z => z.1.1) x1 *
        Real.log (pushMass law (fun z => z.1.1) x1)) =
        -(p true * Real.log (p true) + p false * Real.log (p false)) := by
      simp_rw [hpm_X1, Fintype.sum_bool]
    have hX1Y1 : -(∑ x1 : Bool, ∑ y1 : Bool, pushMass law (fun z => (z.1.1, z.2.1)) (x1, y1) *
        Real.log (pushMass law (fun z => (z.1.1, z.2.1)) (x1, y1))) +
        (p true * Real.log (p true) + p false * Real.log (p false)) =
        r * binEnt (s / 5 + 21 / 40) + (1 - r) * binEnt (s / 5 + 11 / 40) := by
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp_rw [hpm_X1Y1]
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hs0 : 0 ≤ s := hq.1 false
      have hs1 : s ≤ 1 := by linarith [hq.1 true]
      have h_t := ent_split (hp.1 true) (a := s / 5 + 11 / 40) (by linarith) (by linarith)
      have h_f := ent_split (hp.1 false) (a := s / 5 + 21 / 40) (by linarith) (by linarith)
      rw [hp_t] at h_t ⊢
      dsimp [r] at h_t h_f ⊢
      linarith
    simp only [I1]
    linarith
  have hpm_X2 : ∀ x2 : Bool, pushMass law (fun z => z.1.2) x2 = q x2 := by
    intro x2
    simp only [pushMass, law, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single x2]
    · simp only [↓reduceIte]
      have hW : ∀ x1 : Bool, ∑ y1 : Bool, ∑ y2 : Bool, W (x1, x2) (y1, y2) = 1 := by
        intro x1
        have hch := isChannel_W (x1, x2)
        simpa [Fintype.sum_prod_type] using hch.2
      have hW1 : ∀ x1 : Bool,
          ∑ y1 : Bool, ∑ y2 : Bool, p x1 * q x2 * W (x1, x2) (y1, y2) = p x1 * q x2 := by
        intro x1
        simp_rw [← Finset.mul_sum]
        rw [hW x1, mul_one]
      simp_rw [hW1, ← Finset.sum_mul, hp.2, one_mul]
    · intro x2' _ hx2'
      simp [hx2']
    · intro hm
      exact absurd (Finset.mem_univ x2) hm
  have hpm_X2Y2 : ∀ x2 y2 : Bool,
      pushMass law (fun z => (z.1.2, z.2.2)) (x2, y2) =
        q x2 * (if y2 = false then (r / 5 + (if x2 = false then (21 / 40 : ℝ) else 11 / 40))
                else 1 - (r / 5 + (if x2 = false then (21 / 40 : ℝ) else 11 / 40))) := by
    intro x2 y2
    simp only [pushMass, law, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single x2]
    · have hinner : ∀ x1 : Bool, ∑ y1' : Bool, ∑ y2' : Bool,
          (if (x2, y2') = (x2, y2) then p x1 * q x2 * W (x1, x2) (y1', y2') else 0) =
          p x1 * q x2 * W1 x2 x1 y2 := by
        intro x1
        rw [Finset.sum_comm, Finset.sum_eq_single y2]
        · simp only [↓reduceIte, W]
          have hfac : ∑ y1' : Bool, p x1 * q x2 * (W1 x1 x2 y1' * W1 x2 x1 y2) =
              p x1 * q x2 * W1 x2 x1 y2 * ∑ y1' : Bool, W1 x1 x2 y1' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y1' _ => by ring
          rw [hfac, W1_sum, mul_one]
        · intro y2' _ hy2'
          simp [hy2']
        · intro hm
          exact absurd (Finset.mem_univ y2) hm
      simp_rw [hinner]
      cases x2 <;> cases y2 <;> simp [W1, hp_t] <;> dsimp [r] <;> ring
    · intro x2' _ hx2'
      simp [hx2']
    · intro hm
      exact absurd (Finset.mem_univ x2) hm
  have hpm_Y2 : ∀ y2 : Bool,
      pushMass law (fun z => z.2.2) y2 =
        if y2 = false then (s / 4 + r / 5 + 11 / 40) else 1 - (s / 4 + r / 5 + 11 / 40) := by
    intro y2
    rw [pushMass_snd law (fun z => z.1.2) (fun z => z.2.2) y2, Fintype.sum_bool]
    simp_rw [hpm_X2Y2]
    rw [hq_t]
    cases y2 <;> simp only [Bool.true_eq_false, ↓reduceIte] <;> dsimp [r, s] <;> ring
  have hMI2 : mutualInfo law (fun z => z.1.2) (fun z => z.2.2) = I1 s r := by
    simp only [mutualInfo, entropy, Fintype.sum_prod_type]
    have hY2 : -(∑ y2 : Bool, pushMass law (fun z => z.2.2) y2 *
        Real.log (pushMass law (fun z => z.2.2) y2)) =
        binEnt (s / 4 + r / 5 + 11 / 40) := by
      rw [Fintype.sum_bool]
      simp_rw [hpm_Y2]
      simp only [Bool.true_eq_false, ↓reduceIte, binEnt]
      ring
    have hX2 : -(∑ x2 : Bool, pushMass law (fun z => z.1.2) x2 *
        Real.log (pushMass law (fun z => z.1.2) x2)) =
        -(q true * Real.log (q true) + q false * Real.log (q false)) := by
      simp_rw [hpm_X2, Fintype.sum_bool]
    have hX2Y2 : -(∑ x2 : Bool, ∑ y2 : Bool, pushMass law (fun z => (z.1.2, z.2.2)) (x2, y2) *
        Real.log (pushMass law (fun z => (z.1.2, z.2.2)) (x2, y2))) +
        (q true * Real.log (q true) + q false * Real.log (q false)) =
        s * binEnt (r / 5 + 21 / 40) + (1 - s) * binEnt (r / 5 + 11 / 40) := by
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp_rw [hpm_X2Y2]
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hr0 : 0 ≤ r := hp.1 false
      have hr1 : r ≤ 1 := by linarith [hp.1 true]
      have h_t := ent_split (hq.1 true) (a := r / 5 + 11 / 40) (by linarith) (by linarith)
      have h_f := ent_split (hq.1 false) (a := r / 5 + 21 / 40) (by linarith) (by linarith)
      rw [hq_t] at h_t ⊢
      dsimp [s] at h_t h_f ⊢
      linarith
    simp only [I1]
    linarith
  rw [hMI1, hMI2, gRate]

lemma gRate_symm (r s : ℝ) : gRate (1 - r) (1 - s) = gRate r s := by
  have hI1 : ∀ a b : ℝ, I1 (1 - a) (1 - b) = I1 a b := by
    intro a b
    simp only [I1]
    have h1 : (1 - a) / 4 + (1 - b) / 5 + 11 / 40 = 1 - (a / 4 + b / 5 + 11 / 40) := by ring
    have h2 : (1 - b) / 5 + 21 / 40 = 1 - (b / 5 + 11 / 40) := by ring
    have h3 : (1 - b) / 5 + 11 / 40 = 1 - (b / 5 + 21 / 40) := by ring
    rw [h1, h2, h3, binEnt_symm, binEnt_symm, binEnt_symm]
    ring
  simp only [gRate, hI1]

lemma hasDerivAt_I1_line {u v t x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : HasDerivAt (fun τ : ℝ => (1 / 2 : ℝ) + τ * u) u t)
    (hy : HasDerivAt (fun τ : ℝ => (1 / 2 : ℝ) + τ * v) v t)
    (hxe : x = 1 / 2 + t * u) (hye : y = 1 / 2 + t * v) :
    HasDerivAt (fun τ : ℝ => I1 (1 / 2 + τ * u) (1 / 2 + τ * v))
      ((u / 4 + v / 5) * (Real.log (1 - (x / 4 + y / 5 + 11 / 40)) - Real.log (x / 4 + y / 5 + 11 / 40)) -
        u * (binEnt (y / 5 + 21 / 40) - binEnt (y / 5 + 11 / 40)) -
        (v / 5) * (x * (Real.log (1 - (y / 5 + 21 / 40)) - Real.log (y / 5 + 21 / 40)) +
          (1 - x) * (Real.log (1 - (y / 5 + 11 / 40)) - Real.log (y / 5 + 11 / 40)))) t := by
  have ha : HasDerivAt (fun τ : ℝ => (1 / 2 + τ * u) / 4 + (1 / 2 + τ * v) / 5 + 11 / 40)
      (u / 4 + v / 5) t := ((hx.div_const 4).add (hy.div_const 5)).add_const _
  have hb0 : HasDerivAt (fun τ : ℝ => (1 / 2 + τ * v) / 5 + 21 / 40) (v / 5) t :=
    (hy.div_const 5).add_const _
  have hb1 : HasDerivAt (fun τ : ℝ => (1 / 2 + τ * v) / 5 + 11 / 40) (v / 5) t :=
    (hy.div_const 5).add_const _
  have hEa0 : HasDerivAt binEnt
      (Real.log (1 - ((1 / 2 + t * u) / 4 + (1 / 2 + t * v) / 5 + 11 / 40)) -
        Real.log ((1 / 2 + t * u) / 4 + (1 / 2 + t * v) / 5 + 11 / 40))
      ((1 / 2 + t * u) / 4 + (1 / 2 + t * v) / 5 + 11 / 40) := by
    rw [← hxe, ← hye]; exact hasDerivAt_binEnt (by linarith) (by linarith)
  have hEb00 : HasDerivAt binEnt
      (Real.log (1 - ((1 / 2 + t * v) / 5 + 21 / 40)) - Real.log ((1 / 2 + t * v) / 5 + 21 / 40))
      ((1 / 2 + t * v) / 5 + 21 / 40) := by
    rw [← hye]; exact hasDerivAt_binEnt (by linarith) (by linarith)
  have hEb10 : HasDerivAt binEnt
      (Real.log (1 - ((1 / 2 + t * v) / 5 + 11 / 40)) - Real.log ((1 / 2 + t * v) / 5 + 11 / 40))
      ((1 / 2 + t * v) / 5 + 11 / 40) := by
    rw [← hye]; exact hasDerivAt_binEnt (by linarith) (by linarith)
  have hEa := hEa0.comp t ha
  have hEb0 := hEb00.comp t hb0
  have hEb1 := hEb10.comp t hb1
  have hx' : HasDerivAt (fun τ : ℝ => 1 / 2 + τ * u) u t := hx
  have h1x : HasDerivAt (fun τ : ℝ => 1 - (1 / 2 + τ * u)) (-u) t :=
    hx'.const_sub 1
  have hmain := (hEa.sub (hx'.mul hEb0)).sub (h1x.mul hEb1)
  refine hmain.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [← hxe, ← hye]
  ring

lemma hasDerivAt2_I1_line {u v t x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : HasDerivAt (fun τ : ℝ => (1 / 2 : ℝ) + τ * u) u t)
    (hy : HasDerivAt (fun τ : ℝ => (1 / 2 : ℝ) + τ * v) v t)
    (hxe : x = 1 / 2 + t * u) (hye : y = 1 / 2 + t * v) :
    HasDerivAt (fun τ : ℝ =>
      let X := 1 / 2 + τ * u
      let Y := 1 / 2 + τ * v
      (u / 4 + v / 5) * (Real.log (1 - (X / 4 + Y / 5 + 11 / 40)) - Real.log (X / 4 + Y / 5 + 11 / 40)) -
        u * (binEnt (Y / 5 + 21 / 40) - binEnt (Y / 5 + 11 / 40)) -
        (v / 5) * (X * (Real.log (1 - (Y / 5 + 21 / 40)) - Real.log (Y / 5 + 21 / 40)) +
          (1 - X) * (Real.log (1 - (Y / 5 + 11 / 40)) - Real.log (Y / 5 + 11 / 40))))
      ((u / 4 + v / 5) ^ 2 * (-1 / ((x / 4 + y / 5 + 11 / 40) * (1 - (x / 4 + y / 5 + 11 / 40)))) -
        2 * (u * v / 5) * ((Real.log (1 - (y / 5 + 21 / 40)) - Real.log (y / 5 + 21 / 40)) -
          (Real.log (1 - (y / 5 + 11 / 40)) - Real.log (y / 5 + 11 / 40))) -
        (v ^ 2 / 25) * (x * (-1 / ((y / 5 + 21 / 40) * (1 - (y / 5 + 21 / 40)))) +
          (1 - x) * (-1 / ((y / 5 + 11 / 40) * (1 - (y / 5 + 11 / 40)))))) t := by
  have ha : HasDerivAt (fun τ : ℝ => (1 / 2 + τ * u) / 4 + (1 / 2 + τ * v) / 5 + 11 / 40)
      (u / 4 + v / 5) t := ((hx.div_const 4).add (hy.div_const 5)).add_const _
  have hb0 : HasDerivAt (fun τ : ℝ => (1 / 2 + τ * v) / 5 + 21 / 40) (v / 5) t :=
    (hy.div_const 5).add_const _
  have hb1 : HasDerivAt (fun τ : ℝ => (1 / 2 + τ * v) / 5 + 11 / 40) (v / 5) t :=
    (hy.div_const 5).add_const _
  have hLa0 : HasDerivAt (fun z : ℝ => Real.log (1 - z) - Real.log z)
      (-1 / (((1 / 2 + t * u) / 4 + (1 / 2 + t * v) / 5 + 11 / 40) *
        (1 - ((1 / 2 + t * u) / 4 + (1 / 2 + t * v) / 5 + 11 / 40))))
      ((1 / 2 + t * u) / 4 + (1 / 2 + t * v) / 5 + 11 / 40) := by
    rw [← hxe, ← hye]; exact hasDerivAt_binEnt' (by linarith) (by linarith)
  have hLb00 : HasDerivAt (fun z : ℝ => Real.log (1 - z) - Real.log z)
      (-1 / (((1 / 2 + t * v) / 5 + 21 / 40) * (1 - ((1 / 2 + t * v) / 5 + 21 / 40))))
      ((1 / 2 + t * v) / 5 + 21 / 40) := by
    rw [← hye]; exact hasDerivAt_binEnt' (by linarith) (by linarith)
  have hLb10 : HasDerivAt (fun z : ℝ => Real.log (1 - z) - Real.log z)
      (-1 / (((1 / 2 + t * v) / 5 + 11 / 40) * (1 - ((1 / 2 + t * v) / 5 + 11 / 40))))
      ((1 / 2 + t * v) / 5 + 11 / 40) := by
    rw [← hye]; exact hasDerivAt_binEnt' (by linarith) (by linarith)
  have hEb00 : HasDerivAt binEnt
      (Real.log (1 - ((1 / 2 + t * v) / 5 + 21 / 40)) - Real.log ((1 / 2 + t * v) / 5 + 21 / 40))
      ((1 / 2 + t * v) / 5 + 21 / 40) := by
    rw [← hye]; exact hasDerivAt_binEnt (by linarith) (by linarith)
  have hEb10 : HasDerivAt binEnt
      (Real.log (1 - ((1 / 2 + t * v) / 5 + 11 / 40)) - Real.log ((1 / 2 + t * v) / 5 + 11 / 40))
      ((1 / 2 + t * v) / 5 + 11 / 40) := by
    rw [← hye]; exact hasDerivAt_binEnt (by linarith) (by linarith)
  have hLa := hLa0.comp t ha
  have hLb0 := hLb00.comp t hb0
  have hLb1 := hLb10.comp t hb1
  have hEb0 := hEb00.comp t hb0
  have hEb1 := hEb10.comp t hb1
  have h1x : HasDerivAt (fun τ : ℝ => 1 - (1 / 2 + τ * u)) (-u) t :=
    hx.const_sub 1
  have hterm1 := hLa.const_mul (u / 4 + v / 5)
  have hterm2 := (hEb0.sub hEb1).const_mul u
  have hterm3 := ((hx.mul hLb0).add (h1x.mul hLb1)).const_mul (v / 5)
  refine ((hterm1.sub hterm2).sub hterm3).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [← hxe, ← hye]
  ring

lemma gRate_le_half {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    gRate r s ≤ gRate (1 / 2) (1 / 2) := by
  let u : ℝ := r - 1 / 2
  let v : ℝ := s - 1 / 2
  let x : ℝ → ℝ := fun t => 1 / 2 + t * u
  let y : ℝ → ℝ := fun t => 1 / 2 + t * v
  let γ : ℝ → ℝ := fun t => gRate (x t) (y t)
  let L : ℝ → ℝ := fun z => Real.log (1 - z) - Real.log z
  let M : ℝ → ℝ := fun z => -1 / (z * (1 - z))
  let dI1 : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b X Y =>
    (a / 4 + b / 5) * L (X / 4 + Y / 5 + 11 / 40) -
      a * (binEnt (Y / 5 + 21 / 40) - binEnt (Y / 5 + 11 / 40)) -
      (b / 5) * (X * L (Y / 5 + 21 / 40) + (1 - X) * L (Y / 5 + 11 / 40))
  let ddI1 : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b X Y =>
    (a / 4 + b / 5) ^ 2 * M (X / 4 + Y / 5 + 11 / 40) -
      2 * (a * b / 5) * (L (Y / 5 + 21 / 40) - L (Y / 5 + 11 / 40)) -
      (b ^ 2 / 25) * (X * M (Y / 5 + 21 / 40) + (1 - X) * M (Y / 5 + 11 / 40))
  let γ' : ℝ → ℝ := fun t => dI1 u v (x t) (y t) + dI1 v u (y t) (x t)
  let γ'' : ℝ → ℝ := fun t => ddI1 u v (x t) (y t) + ddI1 v u (y t) (x t)
  have hxy_mem : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      x t ∈ Set.Icc (0 : ℝ) 1 ∧ y t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    have hu_b : |u| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [u]; linarith [hr.1], by dsimp [u]; linarith [hr.2]⟩
    have hv_b : |v| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [v]; linarith [hs.1], by dsimp [v]; linarith [hs.2]⟩
    have ht_b : |t| ≤ 1 := abs_le.mpr ht
    have htu : |t * u| ≤ 1 / 2 := by rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg u]
    have htv : |t * v| ≤ 1 / 2 := by rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg v]
    have htu' := abs_le.mp htu
    have htv' := abs_le.mp htv
    exact ⟨⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩,
           ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩⟩
  have hdx : ∀ t, HasDerivAt x u t := fun t => by
    simpa [x] using ((hasDerivAt_id t).mul_const u).const_add (1 / 2 : ℝ)
  have hdy : ∀ t, HasDerivAt y v t := fun t => by
    simpa [y] using ((hasDerivAt_id t).mul_const v).const_add (1 / 2 : ℝ)
  have hConc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) γ := by
    refine concaveOn_Icc_of_hasDerivAt2_nonpos (by norm_num) γ γ' γ'' ?_ ?_ ?_
    · intro t ht
      obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hxy_mem t ht
      have h1 := hasDerivAt_I1_line hx0 hx1 hy0 hy1 (hdx t) (hdy t) rfl rfl
      have h2 := hasDerivAt_I1_line hy0 hy1 hx0 hx1 (hdy t) (hdx t) rfl rfl
      exact h1.add h2
    · intro t ht
      obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hxy_mem t ht
      have h1 := hasDerivAt2_I1_line hx0 hx1 hy0 hy1 (hdx t) (hdy t) rfl rfl
      have h2 := hasDerivAt2_I1_line hy0 hy1 hx0 hx1 (hdy t) (hdx t) rfl rfl
      exact h1.add h2
    · intro t ht
      obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hxy_mem t ht
      set a1 := x t / 4 + y t / 5 + 11 / 40
      set a2 := y t / 4 + x t / 5 + 11 / 40
      set b0 := y t / 5 + 21 / 40
      set b1 := y t / 5 + 11 / 40
      set c0 := x t / 5 + 21 / 40
      set c1 := x t / 5 + 11 / 40
      obtain ⟨hMa1_lo, hMa1_hi⟩ := binEnt_second_bounds (t := a1) (by dsimp [a1]; linarith) (by dsimp [a1]; linarith)
      obtain ⟨hMa2_lo, hMa2_hi⟩ := binEnt_second_bounds (t := a2) (by dsimp [a2]; linarith) (by dsimp [a2]; linarith)
      obtain ⟨hMb0_lo, hMb0_hi⟩ := binEnt_second_bounds (t := b0) (by dsimp [b0]; linarith) (by dsimp [b0]; linarith)
      obtain ⟨hMb1_lo, hMb1_hi⟩ := binEnt_second_bounds (t := b1) (by dsimp [b1]; linarith) (by dsimp [b1]; linarith)
      obtain ⟨hMc0_lo, hMc0_hi⟩ := binEnt_second_bounds (t := c0) (by dsimp [c0]; linarith) (by dsimp [c0]; linarith)
      obtain ⟨hMc1_lo, hMc1_hi⟩ := binEnt_second_bounds (t := c1) (by dsimp [c1]; linarith) (by dsimp [c1]; linarith)
      have hcontL : ∀ p1 p2 : ℝ, p1 ∈ Set.Icc (11 / 40 : ℝ) (29 / 40) →
          p2 ∈ Set.Icc (11 / 40 : ℝ) (29 / 40) → p1 < p2 →
          ∃ ξ ∈ Set.Icc (11 / 40 : ℝ) (29 / 40), L p2 - L p1 = M ξ * (p2 - p1) := by
        intro p1 p2 hp1 hp2 hp12
        have hcont : ContinuousOn L (Set.Icc p1 p2) := fun z hz =>
          (hasDerivAt_binEnt' (by linarith [hp1.1, hz.1]) (by linarith [hp2.2, hz.2])).continuousAt.continuousWithinAt
        have hderiv : ∀ z ∈ Set.Ioo p1 p2, HasDerivAt L (M z) z := fun z hz =>
          hasDerivAt_binEnt' (by linarith [hp1.1, hz.1]) (by linarith [hp2.2, hz.2])
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope L M hp12 hcont hderiv
        have hne : p2 - p1 ≠ 0 := sub_ne_zero.mpr hp12.ne'
        field_simp [hne] at hξ_eq
        exact ⟨ξ, ⟨le_trans hp1.1 hξ_mem.1.le, le_trans hξ_mem.2.le hp2.2⟩, by linarith⟩
      obtain ⟨ξ1, hξ1_mem, hξ1_eq⟩ :=
        hcontL b1 b0 ⟨by dsimp [b1]; linarith, by dsimp [b1]; linarith⟩
          ⟨by dsimp [b0]; linarith, by dsimp [b0]; linarith⟩ (by dsimp [b1, b0]; linarith)
      obtain ⟨ξ2, hξ2_mem, hξ2_eq⟩ :=
        hcontL c1 c0 ⟨by dsimp [c1]; linarith, by dsimp [c1]; linarith⟩
          ⟨by dsimp [c0]; linarith, by dsimp [c0]; linarith⟩ (by dsimp [c1, c0]; linarith)
      obtain ⟨hMξ1_lo, hMξ1_hi⟩ := binEnt_second_bounds hξ1_mem.1 hξ1_mem.2
      obtain ⟨hMξ2_lo, hMξ2_hi⟩ := binEnt_second_bounds hξ2_mem.1 hξ2_mem.2
      have hLb : L b0 - L b1 = M ξ1 / 4 := by
        have : b0 - b1 = 1 / 4 := by dsimp [b0, b1]; ring
        rw [hξ1_eq, this]; ring
      have hLc : L c0 - L c1 = M ξ2 / 4 := by
        have : c0 - c1 = 1 / 4 := by dsimp [c0, c1]; ring
        rw [hξ2_eq, this]; ring
      let A : ℝ := M a1 / 16 + (M a2 - y t * M c0 - (1 - y t) * M c1) / 25
      let C : ℝ := M a2 / 16 + (M a1 - x t * M b0 - (1 - x t) * M b1) / 25
      let B : ℝ := (M a1 - M ξ1 + (M a2 - M ξ2)) / 20
      have hγ''_eq : γ'' t = A * u ^ 2 + 2 * B * u * v + C * v ^ 2 := by
        dsimp only [γ'', ddI1, A, B, C]
        rw [show L (y t / 5 + 21 / 40) - L (y t / 5 + 11 / 40) = M ξ1 / 4 from hLb,
            show L (x t / 5 + 21 / 40) - L (x t / 5 + 11 / 40) = M ξ2 / 4 from hLc]
        ring
      have hA_le : A ≤ -(6679 / 31900 : ℝ) := by
        dsimp only [A]
        have hcomb : -(1600 / 319 : ℝ) ≤ y t * M c0 + (1 - y t) * M c1 := by
          calc -(1600 / 319 : ℝ)
              = y t * -(1600 / 319 : ℝ) + (1 - y t) * -(1600 / 319 : ℝ) := by ring
            _ ≤ y t * M c0 + (1 - y t) * M c1 :=
                add_le_add (mul_le_mul_of_nonneg_left hMc0_lo hy0)
                  (mul_le_mul_of_nonneg_left hMc1_lo (by linarith))
        linarith
      have hC_le : C ≤ -(6679 / 31900 : ℝ) := by
        dsimp only [C]
        have hcomb : -(1600 / 319 : ℝ) ≤ x t * M b0 + (1 - x t) * M b1 := by
          calc -(1600 / 319 : ℝ)
              = x t * -(1600 / 319 : ℝ) + (1 - x t) * -(1600 / 319 : ℝ) := by ring
            _ ≤ x t * M b0 + (1 - x t) * M b1 :=
                add_le_add (mul_le_mul_of_nonneg_left hMb0_lo hx0)
                  (mul_le_mul_of_nonneg_left hMb1_lo (by linarith))
        linarith
      have hB_abs : |B| ≤ (162 / 1595 : ℝ) := by
        dsimp only [B]
        rw [abs_le]
        constructor <;> linarith
      have hcross : 2 * B * u * v ≤ (162 / 1595 : ℝ) * (u ^ 2 + v ^ 2) := by
        have h1 : 2 * B * u * v ≤ 2 * |B| * |u| * |v| := by
          have := le_abs_self (2 * B * u * v)
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          exact this
        have h2 : 2 * |B| * |u| * |v| ≤ |B| * (u ^ 2 + v ^ 2) := by
          have hsq : 0 ≤ (|u| - |v|) ^ 2 := sq_nonneg _
          have habs : 2 * |u| * |v| ≤ |u| ^ 2 + |v| ^ 2 := by linarith
          rw [sq_abs, sq_abs] at habs
          calc 2 * |B| * |u| * |v| = |B| * (2 * |u| * |v|) := by ring
            _ ≤ |B| * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg B)
        have h3 : |B| * (u ^ 2 + v ^ 2) ≤ (162 / 1595 : ℝ) * (u ^ 2 + v ^ 2) :=
          mul_le_mul_of_nonneg_right hB_abs (add_nonneg (sq_nonneg u) (sq_nonneg v))
        linarith
      rw [hγ''_eq]
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
      calc
        A * u ^ 2 + 2 * B * u * v + C * v ^ 2
          ≤ -(6679 / 31900 : ℝ) * u ^ 2 + (162 / 1595 : ℝ) * (u ^ 2 + v ^ 2) +
              -(6679 / 31900 : ℝ) * v ^ 2 := by
              exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA_le hu2) hcross)
                (mul_le_mul_of_nonneg_right hC_le hv2)
        _ = -(3439 / 31900 : ℝ) * (u ^ 2 + v ^ 2) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (add_nonneg hu2 hv2)
  have h1 : (1 / 2 : ℝ) • γ 1 + (1 / 2 : ℝ) • γ (-1) ≤ γ ((1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • (-1)) :=
    hConc.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hγ1 : γ 1 = gRate r s := by simp [γ, x, y, u, v]
  have hγm1 : γ (-1) = gRate (1 - r) (1 - s) := by
    simp only [γ, x, y, u, v]
    congr 1 <;> ring
  have hγ0 : γ 0 = gRate (1 / 2) (1 / 2) := by simp [γ, x, y]
  have hmid : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ) = 0 := by norm_num
  rw [hmid, hγ0, hγ1, hγm1, gRate_symm] at h1
  simp only [smul_eq_mul] at h1
  linarith

lemma gRate_half : gRate (1 / 2) (1 / 2) = phi (1 / 4) := by
  simp only [gRate, I1, binEnt, phi]
  have h_5_8 : Real.log (5 / 8 : ℝ) = Real.log (5 / 4) - Real.log 2 := by
    rw [show (5 / 8 : ℝ) = (5 / 4) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have h_3_8 : Real.log (3 / 8 : ℝ) = Real.log (3 / 4) - Real.log 2 := by
    rw [show (3 / 8 : ℝ) = (3 / 4) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have h_1_2 : (1 / 2 : ℝ) / 4 + (1 / 2 : ℝ) / 5 + 11 / 40 = 1 / 2 := by norm_num
  have h_2_1 : (1 / 2 : ℝ) / 5 + 21 / 40 = 5 / 8 := by norm_num
  have h_1_1 : (1 / 2 : ℝ) / 5 + 11 / 40 = 3 / 8 := by norm_num
  have h_1_m_1_2 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have h_1_m_5_8 : 1 - (5 / 8 : ℝ) = 3 / 8 := by norm_num
  have h_1_m_3_8 : 1 - (3 / 8 : ℝ) = 5 / 8 := by norm_num
  have h_p4 : 1 + (1 / 4 : ℝ) = 5 / 4 := by norm_num
  have h_m4 : 1 - (1 / 4 : ℝ) = 3 / 4 := by norm_num
  have h_log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [h_1_2, h_2_1, h_1_1, h_1_m_1_2, h_1_m_5_8, h_1_m_3_8, h_p4, h_m4, h_log_half, h_5_8, h_3_8]
  ring

lemma hanKobayashiSum_le : hanKobayashiSum W ≤ phi (1 / 4) := by
  refine csSup_le ?_ ?_
  · refine ⟨rateSum W (fun _ => 1 / 2) (fun _ => 1 / 2), fun _ => 1 / 2, fun _ => 1 / 2,
      ⟨fun _ => by norm_num, by simp⟩,
      ⟨fun _ => by norm_num, by simp⟩, rfl⟩
  · rintro r ⟨p, q, hp, hq, rfl⟩
    rw [rateSum_eq_gRate hp hq, ← gRate_half]
    have hp_mem : p false ∈ Set.Icc (0 : ℝ) 1 := by
      have hsum : p false + p true = 1 := by
        have h := hp.2; rw [Fintype.sum_bool] at h; linarith
      exact ⟨hp.1 false, by linarith [hp.1 true]⟩
    have hq_mem : q false ∈ Set.Icc (0 : ℝ) 1 := by
      have hsum : q false + q true = 1 := by
        have h := hq.2; rw [Fintype.sum_bool] at h; linarith
      exact ⟨hq.1 false, by linarith [hq.1 true]⟩
    exact gRate_le_half hp_mem hq_mem

/-! ### Multiletter lower bound and boundedness -/

lemma isLaw_pushMass {Ω A : Type*} [Fintype Ω] [Fintype A]
    {law : Ω → ℝ} (hl : IsLaw law) (a : Ω → A) :
    IsLaw (pushMass law a) := by
  refine ⟨fun x => Finset.sum_nonneg fun w _ => ?_, ?_⟩
  · split_ifs
    · exact hl.1 w
    · exact le_rfl
  · classical
    simp only [pushMass]
    rw [Finset.sum_comm]
    calc
      ∑ w : Ω, ∑ x : A, (if a w = x then law w else 0)
        = ∑ w : Ω, law w := Finset.sum_congr rfl fun w _ => by
            rw [Finset.sum_eq_single (a w)]
            · simp
            · intro x _ hx; rw [if_neg (Ne.symm hx)]
            · intro hm; exact absurd (Finset.mem_univ (a w)) hm
      _ = 1 := hl.2

lemma entropy_nonneg {Ω A : Type*} [Fintype Ω] [Fintype A]
    {law : Ω → ℝ} (hl : IsLaw law) (a : Ω → A) :
    0 ≤ entropy law a := by
  have hpm := isLaw_pushMass hl a
  simp only [entropy, neg_nonneg]
  refine Finset.sum_nonpos fun x _ => ?_
  have hx0 : 0 ≤ pushMass law a x := hpm.1 x
  have hx1 : pushMass law a x ≤ 1 := by
    calc pushMass law a x ≤ ∑ y : A, pushMass law a y :=
          Finset.single_le_sum (fun y _ => hpm.1 y) (Finset.mem_univ x)
      _ = 1 := hpm.2
  rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
  · simp [← hx_eq]
  · exact mul_nonpos_of_nonneg_of_nonpos hx_pos.le (Real.log_nonpos hx_pos.le hx1)

lemma entropy_le_log_card {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A]
    {law : Ω → ℝ} (hl : IsLaw law) (a : Ω → A) :
    entropy law a ≤ Real.log (Fintype.card A) := by
  have hpm := isLaw_pushMass hl a
  set N : ℝ := (Fintype.card A : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : A,
      -(pushMass law a x * Real.log (pushMass law a x)) - pushMass law a x * Real.log N ≤
        1 / N - pushMass law a x := by
    intro x
    set m : ℝ := pushMass law a x
    rcases eq_or_lt_of_le (hpm.1 x) with hm0 | hm_pos
    · have hm0' : m = 0 := hm0.symm
      rw [hm0']
      simp only [zero_mul, neg_zero, sub_zero]
      exact div_nonneg zero_le_one hN_pos.le
    · have hm_pos' : 0 < m := hm_pos
      have hinv_pos : 0 < 1 / (N * m) := div_pos one_pos (mul_pos hN_pos hm_pos')
      have hlog := Real.log_le_sub_one_of_pos hinv_pos
      have hmul : m * Real.log (1 / (N * m)) ≤ m * (1 / (N * m) - 1) :=
        mul_le_mul_of_nonneg_left hlog hm_pos'.le
      have hlog_eq : Real.log (1 / (N * m)) = -(Real.log N + Real.log m) := by
        rw [one_div, Real.log_inv, Real.log_mul hN_pos.ne' hm_pos'.ne']
      have hrhs : m * (1 / (N * m) - 1) = 1 / N - m := by
        field_simp [hN_pos.ne', hm_pos'.ne']
      rw [hlog_eq, hrhs] at hmul
      linarith
  have hsum : entropy law a - Real.log N ≤ 0 := by
    have h1 : entropy law a - Real.log N =
        ∑ x : A, (-(pushMass law a x * Real.log (pushMass law a x)) - pushMass law a x * Real.log N) := by
      simp only [entropy, Finset.sum_sub_distrib, ← Finset.sum_mul, hpm.2, one_mul, Finset.sum_neg_distrib]
    rw [h1]
    calc
      ∑ x : A, (-(pushMass law a x * Real.log (pushMass law a x)) - pushMass law a x * Real.log N)
        ≤ ∑ x : A, (1 / N - pushMass law a x) := Finset.sum_le_sum fun x _ => hterm x
      _ = ∑ _x : A, (1 / N) - ∑ x : A, pushMass law a x :=
          Finset.sum_sub_distrib (f := fun _ : A => 1 / N) (g := fun x => pushMass law a x)
      _ = N * (1 / N) - 1 := by simp [hpm.2, N]
      _ = 0 := by field_simp [hN_pos.ne']; ring
  linarith

lemma isChannel_blockChannel (n : ℕ) : IsChannel (blockChannel W n) := by
  intro x
  refine ⟨fun y => Finset.prod_nonneg fun i _ => (isChannel_W (x.1 i, x.2 i)).1 (y.1 i, y.2 i), ?_⟩
  simp only [blockChannel]
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  refine (Fintype.sum_equiv e _ (fun f => ∏ i : Fin n, W (x.1 i, x.2 i) (f i)) (fun _ => rfl)).trans ?_
  rw [← Fintype.prod_sum (fun i yi => W (x.1 i, x.2 i) yi)]
  exact Finset.prod_eq_one fun i _ => (isChannel_W (x.1 i, x.2 i)).2

lemma isLaw_block_joint {X1 X2 Y1 Y2 : Type*} [Fintype X1] [Fintype X2] [Fintype Y1] [Fintype Y2]
    {W' : Channel X1 X2 Y1 Y2} (hW : IsChannel W')
    {p : X1 → ℝ} {q : X2 → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    IsLaw (fun z : (X1 × X2) × (Y1 × Y2) => p z.1.1 * q z.1.2 * W' z.1 z.2) := by
  refine ⟨fun z => mul_nonneg (mul_nonneg (hp.1 _) (hq.1 _)) ((hW _).1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : X1 × X2, ∑ y : Y1 × Y2, p x.1 * q x.2 * W' x y = p x.1 * q x.2 := by
    intro x
    rw [← Finset.mul_sum, (hW x).2, mul_one]
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hq.2, mul_one, hp.2]

lemma sumCapacity_bddAbove :
    BddAbove {r | ∃ n : ℕ, 0 < n ∧ ∃ (p : (Fin n → Bool) → ℝ) (q : (Fin n → Bool) → ℝ),
      IsLaw p ∧ IsLaw q ∧ r = rateSum (blockChannel W n) p q / (n : ℝ)} := by
  refine ⟨4 * Real.log 2, ?_⟩
  rintro _ ⟨n, hn, p, q, hp, hq, rfl⟩
  let law : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool)) → ℝ :=
    fun z => p z.1.1 * q z.1.2 * blockChannel W n z.1 z.2
  have hlaw : IsLaw law := isLaw_block_joint (isChannel_blockChannel n) hp hq
  have hcard : Real.log (Fintype.card (Fin n → Bool)) = (n : ℝ) * Real.log 2 := by
    simp [Fintype.card_bool, Real.log_pow]
  have hMI1 : mutualInfo law (fun z => z.1.1) (fun z => z.2.1) ≤ 2 * (n : ℝ) * Real.log 2 := by
    have h1 := entropy_le_log_card hlaw (fun z => z.1.1)
    have h2 := entropy_le_log_card hlaw (fun z => z.2.1)
    have h3 := entropy_nonneg hlaw (fun z => (z.1.1, z.2.1))
    rw [hcard] at h1 h2
    dsimp [mutualInfo]
    linarith
  have hMI2 : mutualInfo law (fun z => z.1.2) (fun z => z.2.2) ≤ 2 * (n : ℝ) * Real.log 2 := by
    have h1 := entropy_le_log_card hlaw (fun z => z.1.2)
    have h2 := entropy_le_log_card hlaw (fun z => z.2.2)
    have h3 := entropy_nonneg hlaw (fun z => (z.1.2, z.2.2))
    rw [hcard] at h1 h2
    dsimp [mutualInfo]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  dsimp [rateSum]
  linarith

lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun v => (v 0, v 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by
        funext i
        fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p => f ![p.1, p.2]) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  ring

noncomputable def p2 (x : Fin 2 → Bool) : ℝ :=
  if x 0 = x 1 then 1 / 2 else 0

noncomputable def q2 (x : Fin 2 → Bool) : ℝ :=
  if x 0 ≠ x 1 then 1 / 2 else 0

lemma isLaw_p2 : IsLaw p2 := by
  refine ⟨fun x => by dsimp [p2]; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin2_bool]
  norm_num [p2]

lemma isLaw_q2 : IsLaw q2 := by
  refine ⟨fun x => by dsimp [q2]; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin2_bool]
  norm_num [q2]

lemma le_sumCapacity : (409 / 1600 : ℝ) * phi (200 / 409) ≤ sumCapacity W := by
  let law2 : ((Fin 2 → Bool) × (Fin 2 → Bool)) × ((Fin 2 → Bool) × (Fin 2 → Bool)) → ℝ :=
    fun z => p2 z.1.1 * q2 z.1.2 * blockChannel W 2 z.1 z.2
  have hW_y2_sum : ∀ x1 x2 y1 : Fin 2 → Bool,
      ∑ y2 : Fin 2 → Bool, blockChannel W 2 (x1, x2) (y1, y2) =
        W1 (x1 0) (x2 0) (y1 0) * W1 (x1 1) (x2 1) (y1 1) := by
    intro x1 x2 y1
    simp only [blockChannel, Fin.prod_univ_two, W]
    rw [sum_fin2_bool]
    have h0 : W1 (x2 0) (x1 0) false + W1 (x2 0) (x1 0) true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using W1_sum (x2 0) (x1 0)
    have h1 : W1 (x2 1) (x1 1) false + W1 (x2 1) (x1 1) true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using W1_sum (x2 1) (x1 1)
    have hprod : (W1 (x2 0) (x1 0) false + W1 (x2 0) (x1 0) true) *
        (W1 (x2 1) (x1 1) false + W1 (x2 1) (x1 1) true) = 1 := by rw [h0, h1, mul_one]
    have hfac : W1 (x1 0) (x2 0) (y1 0) * W1 (x2 0) (x1 0) false *
          (W1 (x1 1) (x2 1) (y1 1) * W1 (x2 1) (x1 1) false) +
        W1 (x1 0) (x2 0) (y1 0) * W1 (x2 0) (x1 0) false *
          (W1 (x1 1) (x2 1) (y1 1) * W1 (x2 1) (x1 1) true) +
        W1 (x1 0) (x2 0) (y1 0) * W1 (x2 0) (x1 0) true *
          (W1 (x1 1) (x2 1) (y1 1) * W1 (x2 1) (x1 1) false) +
        W1 (x1 0) (x2 0) (y1 0) * W1 (x2 0) (x1 0) true *
          (W1 (x1 1) (x2 1) (y1 1) * W1 (x2 1) (x1 1) true) =
        W1 (x1 0) (x2 0) (y1 0) * W1 (x1 1) (x2 1) (y1 1) *
          ((W1 (x2 0) (x1 0) false + W1 (x2 0) (x1 0) true) *
            (W1 (x2 1) (x1 1) false + W1 (x2 1) (x1 1) true)) := by ring
    dsimp
    rw [hfac, hprod, mul_one]
  have hW_y1_sum : ∀ x1 x2 y2 : Fin 2 → Bool,
      ∑ y1 : Fin 2 → Bool, blockChannel W 2 (x1, x2) (y1, y2) =
        W1 (x2 0) (x1 0) (y2 0) * W1 (x2 1) (x1 1) (y2 1) := by
    intro x1 x2 y2
    simp only [blockChannel, Fin.prod_univ_two, W]
    rw [sum_fin2_bool]
    have h0 : W1 (x1 0) (x2 0) false + W1 (x1 0) (x2 0) true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using W1_sum (x1 0) (x2 0)
    have h1 : W1 (x1 1) (x2 1) false + W1 (x1 1) (x2 1) true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using W1_sum (x1 1) (x2 1)
    have hprod : (W1 (x1 0) (x2 0) false + W1 (x1 0) (x2 0) true) *
        (W1 (x1 1) (x2 1) false + W1 (x1 1) (x2 1) true) = 1 := by rw [h0, h1, mul_one]
    have hfac : W1 (x1 0) (x2 0) false * W1 (x2 0) (x1 0) (y2 0) *
          (W1 (x1 1) (x2 1) false * W1 (x2 1) (x1 1) (y2 1)) +
        W1 (x1 0) (x2 0) false * W1 (x2 0) (x1 0) (y2 0) *
          (W1 (x1 1) (x2 1) true * W1 (x2 1) (x1 1) (y2 1)) +
        W1 (x1 0) (x2 0) true * W1 (x2 0) (x1 0) (y2 0) *
          (W1 (x1 1) (x2 1) false * W1 (x2 1) (x1 1) (y2 1)) +
        W1 (x1 0) (x2 0) true * W1 (x2 0) (x1 0) (y2 0) *
          (W1 (x1 1) (x2 1) true * W1 (x2 1) (x1 1) (y2 1)) =
        W1 (x2 0) (x1 0) (y2 0) * W1 (x2 1) (x1 1) (y2 1) *
          ((W1 (x1 0) (x2 0) false + W1 (x1 0) (x2 0) true) *
            (W1 (x1 1) (x2 1) false + W1 (x1 1) (x2 1) true)) := by ring
    dsimp
    rw [hfac, hprod, mul_one]
  have hpm_X1 : ∀ x1 : Fin 2 → Bool, pushMass law2 (fun z => z.1.1) x1 = p2 x1 := by
    intro x1
    simp only [pushMass, law2, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x1]
    · simp only [↓reduceIte]
      have hW : ∀ x2 : Fin 2 → Bool,
          ∑ y1 : Fin 2 → Bool, ∑ y2 : Fin 2 → Bool, blockChannel W 2 (x1, x2) (y1, y2) = 1 := by
        intro x2
        have hch := isChannel_blockChannel 2 (x1, x2)
        simpa [Fintype.sum_prod_type] using hch.2
      have hW1 : ∀ x2 : Fin 2 → Bool,
          ∑ y1 : Fin 2 → Bool, ∑ y2 : Fin 2 → Bool, p2 x1 * q2 x2 * blockChannel W 2 (x1, x2) (y1, y2) =
            p2 x1 * q2 x2 := fun x2 => by
        simp_rw [← Finset.mul_sum]
        rw [hW x2, mul_one]
      simp_rw [hW1, ← Finset.mul_sum, isLaw_q2.2, mul_one]
    · intro x1' _ hx1'; simp [hx1']
    · intro hm; exact absurd (Finset.mem_univ x1) hm
  have hpm_X1Y1 : ∀ x1 y1 : Fin 2 → Bool,
      pushMass law2 (fun z => (z.1.1, z.2.1)) (x1, y1) =
        p2 x1 * ((1 / 2 : ℝ) * (W1 (x1 0) false (y1 0) * W1 (x1 1) true (y1 1) +
          W1 (x1 0) true (y1 0) * W1 (x1 1) false (y1 1))) := by
    intro x1 y1
    simp only [pushMass, law2, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x1]
    · have hinner : ∀ x2 : Fin 2 → Bool,
          ∑ y1' : Fin 2 → Bool, ∑ y2' : Fin 2 → Bool,
            (if (x1, y1') = (x1, y1) then p2 x1 * q2 x2 * blockChannel W 2 (x1, x2) (y1', y2') else 0) =
            p2 x1 * q2 x2 * (W1 (x1 0) (x2 0) (y1 0) * W1 (x1 1) (x2 1) (y1 1)) := by
        intro x2
        rw [Finset.sum_eq_single y1]
        · simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum, hW_y2_sum]
        · intro y1' _ hy1'; simp [hy1']
        · intro hm; exact absurd (Finset.mem_univ y1) hm
      simp_rw [hinner]
      rw [sum_fin2_bool]
      simp [q2]
      ring
    · intro x1' _ hx1'; simp [hx1']
    · intro hm; exact absurd (Finset.mem_univ x1) hm
  have hpm_Y1 : ∀ y1 : Fin 2 → Bool,
      pushMass law2 (fun z => z.2.1) y1 =
        if y1 0 = y1 1 then (409 / 1600 : ℝ) else (391 / 1600 : ℝ) := by
    intro y1
    rw [pushMass_snd law2 (fun z => z.1.1) (fun z => z.2.1) y1, sum_fin2_bool]
    simp_rw [hpm_X1Y1]
    rcases Bool.dichotomy (y1 0) with hy0 | hy0 <;> rcases Bool.dichotomy (y1 1) with hy1 | hy1 <;>
      simp [p2, W1, hy0, hy1] <;> norm_num
  have hMI1 : mutualInfo law2 (fun z => z.1.1) (fun z => z.2.1) =
      (409 / 1600 : ℝ) * phi (200 / 409) := by
    simp only [mutualInfo, entropy]
    have hHX1 : -(∑ x1 : Fin 2 → Bool, pushMass law2 (fun z => z.1.1) x1 *
        Real.log (pushMass law2 (fun z => z.1.1) x1)) = Real.log 2 := by
      simp_rw [hpm_X1, sum_fin2_bool]
      simp [p2, one_div, Real.log_inv]
      ring
    have hHY1 : -(∑ y1 : Fin 2 → Bool, pushMass law2 (fun z => z.2.1) y1 *
        Real.log (pushMass law2 (fun z => z.2.1) y1)) =
        -(2 * (409 / 1600 : ℝ) * Real.log (409 / 1600) +
          2 * (391 / 1600 : ℝ) * Real.log (391 / 1600)) := by
      rw [sum_fin2_bool]
      simp_rw [hpm_Y1]
      norm_num
      ring
    have hHX1Y1 : -(∑ p' : (Fin 2 → Bool) × (Fin 2 → Bool),
        pushMass law2 (fun z => (z.1.1, z.2.1)) p' *
        Real.log (pushMass law2 (fun z => (z.1.1, z.2.1)) p')) =
        Real.log 2 - (609 / 1600 : ℝ) * Real.log (609 / 1600) -
          (209 / 1600 : ℝ) * Real.log (209 / 1600) -
          2 * (391 / 1600 : ℝ) * Real.log (391 / 1600) := by
      rw [Fintype.sum_prod_type, sum_fin2_bool]
      simp_rw [sum_fin2_bool, hpm_X1Y1]
      simp [p2, W1]
      have hlog1 : Real.log (609 / 3200 : ℝ) = Real.log (609 / 1600) - Real.log 2 := by
        rw [show (609 / 3200 : ℝ) = (609 / 1600) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      have hlog2 : Real.log (209 / 3200 : ℝ) = Real.log (209 / 1600) - Real.log 2 := by
        rw [show (209 / 3200 : ℝ) = (209 / 1600) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      have hlog3 : Real.log (391 / 3200 : ℝ) = Real.log (391 / 1600) - Real.log 2 := by
        rw [show (391 / 3200 : ℝ) = (391 / 1600) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      norm_num
      rw [hlog1, hlog2, hlog3]
      ring
    have hphi : (409 / 1600 : ℝ) * phi (200 / 409) =
        (609 / 1600 : ℝ) * Real.log (609 / 1600) + (209 / 1600 : ℝ) * Real.log (209 / 1600) -
        2 * (409 / 1600 : ℝ) * Real.log (409 / 1600) := by
      simp only [phi]
      have ha : Real.log ((1 : ℝ) + 200 / 409) = Real.log (609 / 1600) - Real.log (409 / 1600) := by
        rw [show (1 : ℝ) + 200 / 409 = (609 / 1600) / (409 / 1600) by norm_num]
        exact Real.log_div (by norm_num) (by norm_num)
      have hb : Real.log ((1 : ℝ) - 200 / 409) = Real.log (209 / 1600) - Real.log (409 / 1600) := by
        rw [show (1 : ℝ) - 200 / 409 = (209 / 1600) / (409 / 1600) by norm_num]
        exact Real.log_div (by norm_num) (by norm_num)
      rw [ha, hb]
      ring
    linarith
  -- Second user
  have hpm_X2 : ∀ x2 : Fin 2 → Bool, pushMass law2 (fun z => z.1.2) x2 = q2 x2 := by
    intro x2
    simp only [pushMass, law2, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single x2]
    · simp only [↓reduceIte]
      have hW : ∀ x1 : Fin 2 → Bool,
          ∑ y1 : Fin 2 → Bool, ∑ y2 : Fin 2 → Bool, blockChannel W 2 (x1, x2) (y1, y2) = 1 := by
        intro x1
        have hch := isChannel_blockChannel 2 (x1, x2)
        simpa [Fintype.sum_prod_type] using hch.2
      have hW1 : ∀ x1 : Fin 2 → Bool,
          ∑ y1 : Fin 2 → Bool, ∑ y2 : Fin 2 → Bool, p2 x1 * q2 x2 * blockChannel W 2 (x1, x2) (y1, y2) =
            p2 x1 * q2 x2 := fun x1 => by
        simp_rw [← Finset.mul_sum]
        rw [hW x1, mul_one]
      simp_rw [hW1, ← Finset.sum_mul, isLaw_p2.2, one_mul]
    · intro x2' _ hx2'; simp [hx2']
    · intro hm; exact absurd (Finset.mem_univ x2) hm
  have hpm_X2Y2 : ∀ x2 y2 : Fin 2 → Bool,
      pushMass law2 (fun z => (z.1.2, z.2.2)) (x2, y2) =
        q2 x2 * ((1 / 2 : ℝ) * (W1 (x2 0) false (y2 0) * W1 (x2 1) false (y2 1) +
          W1 (x2 0) true (y2 0) * W1 (x2 1) true (y2 1))) := by
    intro x2 y2
    simp only [pushMass, law2, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single x2]
    · have hinner : ∀ x1 : Fin 2 → Bool,
          ∑ y1' : Fin 2 → Bool, ∑ y2' : Fin 2 → Bool,
            (if (x2, y2') = (x2, y2) then p2 x1 * q2 x2 * blockChannel W 2 (x1, x2) (y1', y2') else 0) =
            p2 x1 * q2 x2 * (W1 (x2 0) (x1 0) (y2 0) * W1 (x2 1) (x1 1) (y2 1)) := by
        intro x1
        rw [Finset.sum_comm, Finset.sum_eq_single y2]
        · simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum, hW_y1_sum]
        · intro y2' _ hy2'; simp [hy2']
        · intro hm; exact absurd (Finset.mem_univ y2) hm
      simp_rw [hinner]
      rw [sum_fin2_bool]
      simp [p2]
      ring
    · intro x2' _ hx2'; simp [hx2']
    · intro hm; exact absurd (Finset.mem_univ x2) hm
  have hpm_Y2 : ∀ y2 : Fin 2 → Bool,
      pushMass law2 (fun z => z.2.2) y2 =
        if y2 0 ≠ y2 1 then (409 / 1600 : ℝ) else (391 / 1600 : ℝ) := by
    intro y2
    rw [pushMass_snd law2 (fun z => z.1.2) (fun z => z.2.2) y2, sum_fin2_bool]
    simp_rw [hpm_X2Y2]
    rcases Bool.dichotomy (y2 0) with hy0 | hy0 <;> rcases Bool.dichotomy (y2 1) with hy1 | hy1 <;>
      simp [q2, W1, hy0, hy1] <;> norm_num
  have hMI2 : mutualInfo law2 (fun z => z.1.2) (fun z => z.2.2) =
      (409 / 1600 : ℝ) * phi (200 / 409) := by
    simp only [mutualInfo, entropy]
    have hHX2 : -(∑ x2 : Fin 2 → Bool, pushMass law2 (fun z => z.1.2) x2 *
        Real.log (pushMass law2 (fun z => z.1.2) x2)) = Real.log 2 := by
      simp_rw [hpm_X2, sum_fin2_bool]
      simp [q2, one_div, Real.log_inv]
      ring
    have hHY2 : -(∑ y2 : Fin 2 → Bool, pushMass law2 (fun z => z.2.2) y2 *
        Real.log (pushMass law2 (fun z => z.2.2) y2)) =
        -(2 * (409 / 1600 : ℝ) * Real.log (409 / 1600) +
          2 * (391 / 1600 : ℝ) * Real.log (391 / 1600)) := by
      rw [sum_fin2_bool]
      simp_rw [hpm_Y2]
      norm_num
      ring
    have hHX2Y2 : -(∑ p' : (Fin 2 → Bool) × (Fin 2 → Bool),
        pushMass law2 (fun z => (z.1.2, z.2.2)) p' *
        Real.log (pushMass law2 (fun z => (z.1.2, z.2.2)) p')) =
        Real.log 2 - (609 / 1600 : ℝ) * Real.log (609 / 1600) -
          (209 / 1600 : ℝ) * Real.log (209 / 1600) -
          2 * (391 / 1600 : ℝ) * Real.log (391 / 1600) := by
      rw [Fintype.sum_prod_type, sum_fin2_bool]
      simp_rw [sum_fin2_bool, hpm_X2Y2]
      simp [q2, W1]
      have hlog1 : Real.log (609 / 3200 : ℝ) = Real.log (609 / 1600) - Real.log 2 := by
        rw [show (609 / 3200 : ℝ) = (609 / 1600) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      have hlog2 : Real.log (209 / 3200 : ℝ) = Real.log (209 / 1600) - Real.log 2 := by
        rw [show (209 / 3200 : ℝ) = (209 / 1600) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      have hlog3 : Real.log (391 / 3200 : ℝ) = Real.log (391 / 1600) - Real.log 2 := by
        rw [show (391 / 3200 : ℝ) = (391 / 1600) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      norm_num
      rw [hlog1, hlog2, hlog3]
      ring
    have hphi : (409 / 1600 : ℝ) * phi (200 / 409) =
        (609 / 1600 : ℝ) * Real.log (609 / 1600) + (209 / 1600 : ℝ) * Real.log (209 / 1600) -
        2 * (409 / 1600 : ℝ) * Real.log (409 / 1600) := by
      simp only [phi]
      have ha : Real.log ((1 : ℝ) + 200 / 409) = Real.log (609 / 1600) - Real.log (409 / 1600) := by
        rw [show (1 : ℝ) + 200 / 409 = (609 / 1600) / (409 / 1600) by norm_num]
        exact Real.log_div (by norm_num) (by norm_num)
      have hb : Real.log ((1 : ℝ) - 200 / 409) = Real.log (209 / 1600) - Real.log (409 / 1600) := by
        rw [show (1 : ℝ) - 200 / 409 = (209 / 1600) / (409 / 1600) by norm_num]
        exact Real.log_div (by norm_num) (by norm_num)
      rw [ha, hb]
      ring
    linarith
  have hrate : rateSum (blockChannel W 2) p2 q2 / (2 : ℝ) = (409 / 1600 : ℝ) * phi (200 / 409) := by
    dsimp [rateSum]
    change (mutualInfo law2 (fun z => z.1.1) (fun z => z.2.1) +
      mutualInfo law2 (fun z => z.1.2) (fun z => z.2.2)) / 2 = _
    rw [hMI1, hMI2]
    ring
  refine le_csSup sumCapacity_bddAbove ?_
  exact ⟨2, by norm_num, p2, q2, isLaw_p2, isLaw_q2, hrate.symm⟩

/-! ### Strict inequality via Taylor bounds on `phi` -/

lemma hasDerivAt_phi {t : ℝ} (h0 : -1 < t) (h1 : t < 1) :
    HasDerivAt phi (Real.log (1 + t) - Real.log (1 - t)) t := by
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hd1 := ((hasDerivAt_id t).const_add (1 : ℝ)).mul
    ((Real.hasDerivAt_log hp.ne').comp t ((hasDerivAt_id t).const_add (1 : ℝ)))
  have hd2 := ((hasDerivAt_id t).const_sub (1 : ℝ)).mul
    ((Real.hasDerivAt_log hm.ne').comp t ((hasDerivAt_id t).const_sub (1 : ℝ)))
  refine (hd1.add hd2).congr_deriv ?_
  simp only [Function.comp_apply, id_eq]
  field_simp [hp.ne', hm.ne']
  ring

lemma hasDerivAt_phi' {t : ℝ} (h0 : -1 < t) (h1 : t < 1) :
    HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hd1 := (Real.hasDerivAt_log hp.ne').comp t ((hasDerivAt_id t).const_add (1 : ℝ))
  have hd2 := (Real.hasDerivAt_log hm.ne').comp t ((hasDerivAt_id t).const_sub (1 : ℝ))
  refine (hd1.sub hd2).congr_deriv ?_
  have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [hp.ne', hm.ne', h1t2]
  ring

lemma nonneg_of_hasDerivAt2_nonneg {x : ℝ} (hx : 0 ≤ x) (F F' F'' : ℝ → ℝ)
    (hF0 : F 0 = 0) (hF'0 : F' 0 = 0)
    (hF : ∀ t ∈ Set.Icc 0 x, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc 0 x, HasDerivAt F' (F'' t) t)
    (hF'' : ∀ t ∈ Set.Icc 0 x, 0 ≤ F'' t) :
    0 ≤ F x := by
  have hMonoF' : MonotoneOn F' (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t ht => (hF' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hF'' t (interior_subset ht))
  have hF'_nn : ∀ t ∈ Set.Icc 0 x, 0 ≤ F' t := by
    intro t ht
    rw [← hF'0]
    exact hMonoF' ⟨le_rfl, hx⟩ ht ht.1
  have hMonoF : MonotoneOn F (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hF'_nn t (interior_subset ht))
  rw [← hF0]
  exact hMonoF ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx

lemma phi_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ^ 2 + x ^ 4 / 6 ≤ phi x := by
  let F : ℝ → ℝ := fun t => phi t - (t ^ 2 + t ^ 4 / 6)
  let F' : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) - (2 * t + 2 * t ^ 3 / 3)
  let F'' : ℝ → ℝ := fun t => 2 / (1 - t ^ 2) - (2 + 2 * t ^ 2)
  have h0 : 0 ≤ F x := by
    refine nonneg_of_hasDerivAt2_nonneg hx0 F F' F'' (by simp [F, phi]) (by simp [F']) ?_ ?_ ?_
    · intro t ht
      have hp := hasDerivAt_phi (t := t) (by linarith [ht.1]) (by linarith [ht.2])
      have hpoly : HasDerivAt (fun τ : ℝ => τ ^ 2 + τ ^ 4 / 6) (2 * t + 2 * t ^ 3 / 3) t := by
        refine ((hasDerivAt_pow 2 t).add ((hasDerivAt_pow 4 t).div_const 6)).congr_deriv ?_
        norm_num; ring
      exact hp.sub hpoly
    · intro t ht
      have hp' := hasDerivAt_phi' (t := t) (by linarith [ht.1]) (by linarith [ht.2])
      have hpoly' : HasDerivAt (fun τ : ℝ => 2 * τ + 2 * τ ^ 3 / 3) (2 + 2 * t ^ 2) t := by
        refine (((hasDerivAt_id t).const_mul 2).add (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).congr_deriv ?_
        norm_num; ring
      exact hp'.sub hpoly'
    · intro t ht
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      dsimp only [F'']
      rw [sub_nonneg, le_div_iff₀ h1t2]
      nlinarith [sq_nonneg t]
  dsimp only [F] at h0
  linarith

lemma phi_upper {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    phi x ≤ x ^ 2 + x ^ 4 / 6 + (16 / 225 : ℝ) * x ^ 6 := by
  let F : ℝ → ℝ := fun t => t ^ 2 + t ^ 4 / 6 + (16 / 225 : ℝ) * t ^ 6 - phi t
  let F' : ℝ → ℝ := fun t => (2 * t + 2 * t ^ 3 / 3 + (32 / 75 : ℝ) * t ^ 5) -
    (Real.log (1 + t) - Real.log (1 - t))
  let F'' : ℝ → ℝ := fun t => (2 + 2 * t ^ 2 + (32 / 15 : ℝ) * t ^ 4) - 2 / (1 - t ^ 2)
  have h0 : 0 ≤ F x := by
    refine nonneg_of_hasDerivAt2_nonneg hx0 F F' F'' (by simp [F, phi]) (by simp [F']) ?_ ?_ ?_
    · intro t ht
      have hp := hasDerivAt_phi (t := t) (by linarith [ht.1]) (by linarith [ht.2])
      have hpoly : HasDerivAt (fun τ : ℝ => τ ^ 2 + τ ^ 4 / 6 + (16 / 225 : ℝ) * τ ^ 6)
          (2 * t + 2 * t ^ 3 / 3 + (32 / 75 : ℝ) * t ^ 5) t := by
        refine (((hasDerivAt_pow 2 t).add ((hasDerivAt_pow 4 t).div_const 6)).add
          ((hasDerivAt_pow 6 t).const_mul (16 / 225 : ℝ))).congr_deriv ?_
        norm_num; ring
      exact hpoly.sub hp
    · intro t ht
      have hp' := hasDerivAt_phi' (t := t) (by linarith [ht.1]) (by linarith [ht.2])
      have hpoly' : HasDerivAt (fun τ : ℝ => 2 * τ + 2 * τ ^ 3 / 3 + (32 / 75 : ℝ) * τ ^ 5)
          (2 + 2 * t ^ 2 + (32 / 15 : ℝ) * t ^ 4) t := by
        refine ((((hasDerivAt_id t).const_mul 2).add (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).add
          ((hasDerivAt_pow 5 t).const_mul (32 / 75 : ℝ))).congr_deriv ?_
        norm_num; ring
      exact hpoly'.sub hp'
    · intro t ht
      have h1t2 : (15 / 16 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1t2_pos : 0 < 1 - t ^ 2 := by linarith
      dsimp only [F'']
      rw [sub_nonneg, div_le_iff₀ h1t2_pos]
      have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht.1 4
      nlinarith
  dsimp only [F] at h0
  linarith

lemma phi_quarter_lt : phi (1 / 4) < (409 / 1600 : ℝ) * phi (200 / 409) := by
  have hup := phi_upper (x := 1 / 4) (by norm_num) (by norm_num)
  have hlo := phi_lower (x := 200 / 409) (by norm_num) (by norm_num)
  nlinarith

end Mse4690736Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4690736.main) := by
  intro hmain
  have heq := hmain Bool Bool Bool Bool Mse4690736Disproof.W
    Mse4690736Disproof.isChannel_W
    Mse4690736Disproof.weakInDirection_W
    Mse4690736Disproof.weakInDirection_swap_W
  have h1 := Mse4690736Disproof.hanKobayashiSum_le
  have h2 := Mse4690736Disproof.le_sumCapacity
  have h3 := Mse4690736Disproof.phi_quarter_lt
  linarith
