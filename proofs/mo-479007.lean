import OMAStatements.S_mo_479007

open MeasureTheory
open scoped NNReal ENNReal Pointwise

namespace OMA.Counterexample

open OMA.S_mo_479007

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
universe u

private abbrev Q := ULift.{u} ℚ_[2]

noncomputable scoped instance : NormedField Q.{u} where
  __ := ULift.field
  __ := ULift.normedAddCommGroup
  norm_mul x y := norm_mul x.down y.down
  dist_eq x y := by
    change dist x.down y.down = ‖-x.down + y.down‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]

private lemma isometry_up : Isometry (ULift.up : ℚ_[2] → Q.{u}) :=
  Isometry.of_dist_eq fun _ _ => rfl

scoped instance : ProperSpace Q.{u} where
  isCompact_closedBall x r := by
    have he : ULift.up '' Metric.closedBall x.down r = Metric.closedBall x r := by
      ext ⟨y⟩
      simp [Metric.mem_closedBall, isometry_up.dist_eq]
    rw [← he]
    exact (isCompact_closedBall _ _).image isometry_up.continuous

scoped instance : IsUltrametricDist Q.{u} :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (fun x y => IsUltrametricDist.norm_add_le_max x.down y.down)

private lemma two_ne_zero : (2 : Q.{u}) ≠ 0 := by
  intro h
  have he : (2 : ℚ_[2]) = 0 := congrArg ULift.down h
  norm_num at he

private lemma down_ne_zero {x : Q.{u}} (hx : x ≠ 0) : x.down ≠ 0 :=
  fun h => hx (ULift.ext _ _ h)

private lemma norm_two : ‖(2 : Q.{u})‖ = (1 / 2 : ℝ) := by
  change ‖(2 : ℚ_[2])‖ = _
  simpa using (Padic.norm_p (p := 2))

private lemma nondiscrete : ¬ DiscreteTopology Q.{u} := by
  intro h
  have := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_singleton_iff.mp
    (isOpen_discrete ({0} : Set Q.{u}))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  have he := hball ((2 : Q.{u}) ^ n) (by rwa [dist_zero_right, norm_pow, norm_two])
  exact (pow_ne_zero n two_ne_zero) he

private lemma unit_ball_split :
    Metric.closedBall (0 : Q.{u}) 1 =
      Metric.closedBall 0 (1 / 2) ∪
        (fun x : Q.{u} => -1 + x) ⁻¹' Metric.closedBall 0 (1 / 2) := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_union, Set.mem_preimage]
  constructor
  · intro hx
    let a : ℤ_[2] := ⟨x.down, hx⟩
    let r := PadicInt.toZMod a
    have hr : r.val < 2 := ZMod.val_lt r
    have hk : a - (r.val : ℤ_[2]) ∈ RingHom.ker PadicInt.toZMod := by
      change PadicInt.toZMod (a - (r.val : ℤ_[2])) = 0
      rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at hk
    have hsmall := (PadicInt.norm_le_pow_iff_mem_span_pow (a - (r.val : ℤ_[2])) 1).2
      (by simpa using hk)
    have hs : ‖x - (r.val : Q.{u})‖ ≤ (1 / 2 : ℝ) := by
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at hsmall
      change ‖x - (r.val : Q.{u})‖ ≤ _ at hsmall
      convert hsmall using 1
      norm_num
    have hv : r.val = 0 ∨ r.val = 1 := by omega
    rcases hv with hv | hv
    · left
      simpa [hv] using hs
    · right
      simpa [hv, sub_eq_add_neg, add_comm] using hs
  · rintro (h | h)
    · linarith
    · calc
        ‖x‖ = ‖1 + (-1 + x)‖ := by rw [← add_assoc]; simp
        _ ≤ max ‖(1 : Q.{u})‖ ‖-1 + x‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le (by simp) (by linarith)

private lemma balls_disjoint :
    Disjoint (Metric.closedBall (0 : Q.{u}) (1 / 2))
      ((fun x : Q.{u} => -1 + x) ⁻¹' Metric.closedBall 0 (1 / 2)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_preimage] at hx hy
  have h := IsUltrametricDist.norm_add_le_max x (-(-1 + x))
  rw [show x + -(-1 + x) = 1 by ring, norm_one, norm_neg] at h
  linarith [h.trans (max_le hx hy)]

private lemma smul_ball (g : Q.{u}ˣ) :
    g • Metric.closedBall (0 : Q.{u}) 1 = Metric.closedBall 0 ‖(g : Q.{u})‖ := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Metric.mem_closedBall, dist_zero_right, Units.smul_def, Units.val_inv_eq_inv_val]
  change ‖(g : Q.{u})⁻¹ * x‖ ≤ 1 ↔ _
  rw [norm_mul, norm_inv]
  rw [← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr g.ne_zero), one_mul]

private lemma modulus_two : modulus (2 : Q.{u}) = (1 / 2 : ℝ≥0) := by
  classical
  let : MeasurableSpace Q.{u} := borel Q.{u}
  let : BorelSpace Q.{u} := ⟨rfl⟩
  let μ : Measure Q.{u} := Measure.addHaar
  let B := Metric.closedBall (0 : Q.{u}) 1
  let C := Metric.closedBall (0 : Q.{u}) (1 / 2)
  have hB : μ B ≠ ∞ := (isCompact_closedBall (0 : Q.{u}) 1).measure_lt_top.ne
  have hB0 : μ B ≠ 0 := (lt_of_lt_of_le
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one))
    (measure_mono Metric.ball_subset_closedBall)).ne'
  have hsum : μ B = μ C + μ C := by
    rw [show B = C ∪ (fun x : Q.{u} => -1 + x) ⁻¹' C from unit_ball_split,
      measure_union balls_disjoint (Metric.isClosed_closedBall.measurableSet.preimage
        (by fun_prop)), measure_preimage_add]
  let g : Q.{u}ˣ := Units.mk0 2 two_ne_zero
  have hg : μ (g • B) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * μ B := by
    rw [show g • B = C by simpa [g, B, C, norm_two] using smul_ball g, hsum]
    rw [← two_mul, ← mul_assoc, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
    norm_num
  simpa [modulus, g, two_ne_zero] using
    (distribHaarChar_eq_of_measure_smul_eq_mul hB0 hB hg)

private noncomputable def modHom : Q.{u} →*₀ ℝ≥0 where
  toFun := modulus
  map_zero' := by simp [modulus]
  map_one' := by
    have hu : Units.mk0 (1 : Q.{u}) one_ne_zero = 1 := by ext; rfl
    simp [modulus, hu]
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx, modulus]
    by_cases hy : y = 0
    · simp [hy, modulus]
    have hxy := mul_ne_zero hx hy
    have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by
      ext
      rfl
    simp [modulus, hx, hy, hxy, hu]

private lemma modulus_norm_one {x : Q.{u}} (hx : ‖x‖ = 1) : modulus x = 1 := by
  classical
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  let : MeasurableSpace Q.{u} := borel Q.{u}
  let : BorelSpace Q.{u} := ⟨rfl⟩
  let μ : Measure Q.{u} := Measure.addHaar
  let B := Metric.closedBall (0 : Q.{u}) 1
  have hB : μ B ≠ ∞ := (isCompact_closedBall (0 : Q.{u}) 1).measure_lt_top.ne
  have hB0 : μ B ≠ 0 := (lt_of_lt_of_le
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one))
    (measure_mono Metric.ball_subset_closedBall)).ne'
  let g : Q.{u}ˣ := Units.mk0 x hx0
  have hg : μ (g • B) = ((1 : ℝ≥0) : ℝ≥0∞) * μ B := by
    rw [show g • B = B by simpa [g, B, hx] using smul_ball g]
    simp
  simpa [modulus, g, hx0] using
    (distribHaarChar_eq_of_measure_smul_eq_mul hB0 hB hg)

private lemma modulus_eq_norm (x : Q.{u}) : (modulus x : ℝ) = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, modulus]
  let k := x.down.valuation
  let y : Q.{u} := x / (2 : Q.{u}) ^ k
  have hn : ‖(2 : Q.{u}) ^ k‖ = (1 / 2 : ℝ) ^ k := by rw [norm_zpow, norm_two]
  have hxnorm : ‖x‖ = (1 / 2 : ℝ) ^ k := by
    change ‖x.down‖ = _
    rw [Padic.norm_eq_zpow_neg_valuation (x := x.down) (down_ne_zero hx), zpow_neg, ← inv_zpow]
    norm_num [k]
  have hy : ‖y‖ = 1 := by
    rw [norm_div, hxnorm, hn, div_self (by positivity)]
  have he : x = y * (2 : Q.{u}) ^ k := by
    exact (div_mul_cancel₀ _ (zpow_ne_zero _ two_ne_zero)).symm
  have hm : modHom y = 1 := modulus_norm_one hy
  have ht : modHom 2 = 1 / 2 := modulus_two
  change (modHom x : ℝ) = ‖x‖
  rw [hxnorm, he, map_mul, hm, one_mul, map_zpow₀, ht]
  push_cast
  norm_num

private noncomputable def exponent : ℝ := Real.logb 2 (5 / 2)

private lemma exponent_lower : 1 < exponent := by
  unfold exponent
  rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

private lemma exponent_upper : exponent < 2 := by
  have h := Real.logb_lt_logb (b := 2) (x := 5 / 2) (y := 2 ^ (2 : ℕ))
    (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  simpa [exponent] using h

private noncomputable def param : ℝ≥0∞ := ENNReal.ofReal exponent

private lemma param_real : param.toReal = exponent :=
  ENNReal.toReal_ofReal (by linarith [exponent_lower])

private lemma param_ne_top : param ≠ ∞ := ENNReal.ofReal_ne_top

private lemma power_value {x : Q.{u}} (hx : x ≠ 0) :
    ‖x‖ ^ exponent = (5 / 2 : ℝ) ^ (-x.down.valuation) := by
  change ‖x.down‖ ^ exponent = _
  rw [Padic.norm_eq_zpow_neg_valuation (x := x.down) (down_ne_zero hx)]
  change ((2 : ℝ) ^ (-x.down.valuation)) ^ exponent = _
  rw [← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul_intCast (by norm_num : (0 : ℝ) ≤ 2)]
  unfold exponent
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

private lemma even_fraction_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, ∃ a b : ℕ, Even a ∧ Odd b ∧ f i = (a : ℝ) / b) :
    ∃ a b : ℕ, Even a ∧ Odd b ∧ ∑ i ∈ s, f i = (a : ℝ) / b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by decide, by decide, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨c, d, hc, hd, hcd⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨a * d + c * b, b * d, (ha.mul_right d).add (hc.mul_right b), hb.mul hd, ?_⟩
    rw [Finset.sum_insert hi, hab, hcd]
    push_cast
    rw [div_add_div _ _ (by exact_mod_cast hb.pos.ne') (by exact_mod_cast hd.pos.ne'),
      mul_comm (b : ℝ) (c : ℝ)]

private lemma even_fraction_of_small {x : Q.{u}} (hx : ‖x‖ ^ exponent < 1) :
    ∃ a b : ℕ, Even a ∧ Odd b ∧ ‖x‖ ^ exponent = (a : ℝ) / b := by
  by_cases hx0 : x = 0
  · exact ⟨0, 1, by decide, by decide, by
      simp [hx0, Real.zero_rpow (by linarith [exponent_lower] : exponent ≠ 0)]⟩
  rw [power_value hx0] at hx ⊢
  have hk : 0 < x.down.valuation := by
    have := (zpow_lt_one_iff_right₀ (by norm_num : (1 : ℝ) < 5 / 2)).mp hx
    omega
  let k := x.down.valuation.toNat
  have hk' : (k : ℤ) = x.down.valuation := Int.toNat_of_nonneg hk.le
  have hk0 : k ≠ 0 := by omega
  refine ⟨2 ^ k, 5 ^ k, (show Even (2 : ℕ) by decide).pow_of_ne_zero hk0,
    (show Odd (5 : ℕ) by decide).pow, ?_⟩
  rw [← hk', zpow_neg, zpow_natCast]
  push_cast
  rw [div_pow, inv_div]

private lemma support_of_unit {n : ℕ} (x : Fin n → Q.{u}) (hx : pLength param x = 1) :
    ∃ i, ‖x i‖ = 1 ∧ ∀ j, j ≠ i → x j = 0 := by
  classical
  let f : Fin n → ℝ := fun i => ‖x i‖ ^ exponent
  have hf (i : Fin n) : 0 ≤ f i := Real.rpow_nonneg (norm_nonneg _) _
  have hx' : (∑ i, f i) ^ exponent⁻¹ = 1 := by
    simpa [pLength, param_ne_top, param_real, modulus_eq_norm, one_div, f] using hx
  have hsum : ∑ i, f i = 1 := by
    have hs : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => hf i
    have hne : exponent ≠ 0 := by linarith [exponent_lower]
    simpa [Real.rpow_inv_rpow hs hne] using congrArg (fun r : ℝ => r ^ exponent) hx'
  have hex : ∃ i, f i = 1 := by
    by_contra! h
    have hs (i : Fin n) : f i < 1 := by
      refine lt_of_le_of_ne (le_trans ?_ hsum.le) (h i)
      exact Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
    obtain ⟨a, b, ha, hb, he⟩ := even_fraction_sum Finset.univ f
      (fun i _ => even_fraction_of_small (hs i))
    rw [hsum] at he
    have hab : (b : ℝ) = (a : ℝ) := by
      simpa using (eq_div_iff (by exact_mod_cast hb.pos.ne' : (b : ℝ) ≠ 0)).mp he
    have heq : b = a := by exact_mod_cast hab
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    omega
  obtain ⟨i, hi⟩ := hex
  have hp : 0 < exponent := by linarith [exponent_lower]
  have hi' : ‖x i‖ = 1 := by
    apply (Real.rpow_left_inj (norm_nonneg _) zero_le_one hp.ne').mp
    simpa [f] using hi
  refine ⟨i, hi', ?_⟩
  intro j hj
  have hrest := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  rw [hi, hsum] at hrest
  have hjle : f j ≤ ∑ k ∈ Finset.univ.erase i, f k :=
    Finset.single_le_sum (fun k _ => hf k) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hjz : f j = 0 := by linarith [hf j]
  by_contra hne
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _).ne' hjz

private lemma transitive : transitiveInEveryDimension Q.{u} param := by
  classical
  intro n x y hx hy
  obtain ⟨i, hi, hxi⟩ := support_of_unit x hx
  obtain ⟨j, hj, hyj⟩ := support_of_unit y hy
  have hxi0 : x i ≠ 0 := by intro h; simp [h] at hi
  have hyj0 : y j ≠ 0 := by intro h; simp [h] at hj
  let u := y j / x i
  have hu : ‖u‖ = 1 := by simp [u, norm_div, hi, hj]
  let g : Q.{u}ˣ := Units.mk0 u (div_ne_zero hyj0 hxi0)
  let e := Equiv.swap j i
  let L : (Fin n → Q.{u}) ≃ₗ[Q.{u}] (Fin n → Q.{u}) :=
    (LinearEquiv.funCongrLeft Q.{u} Q.{u} e).trans (LinearEquiv.smulOfUnit g)
  have hL (v : Fin n → Q.{u}) (k : Fin n) : L v k = u * v (e k) := rfl
  have he : e j = i := Equiv.swap_apply_left j i
  refine ⟨L, ?_, ?_⟩
  · intro v
    simp only [pLength, param_ne_top, if_false, param_real, modulus_eq_norm, hL,
      norm_mul, hu, one_mul]
    exact congrArg (fun r : ℝ => r ^ (1 / exponent))
      (Equiv.sum_comp e (fun k => ‖v k‖ ^ exponent))
  · funext k
    rw [hL]
    by_cases hk : k = j
    · subst k
      rw [he, div_mul_cancel₀ _ hxi0]
    · have hki : e k ≠ i := fun h => hk (e.injective (h.trans he.symm))
      rw [hxi _ hki, hyj _ hk, mul_zero]

private lemma param_not_degree (d : ℕ∞) : param ≠ d.toENNReal := by
  induction d using ENat.recTopCoe with
  | top => simpa only [ENat.toENNReal_top] using param_ne_top
  | coe n =>
    intro h
    have hn : exponent = (n : ℝ) := by
      simpa only [param_real, ENat.toENNReal_coe, ENNReal.toReal_natCast] using
        congrArg ENNReal.toReal h
    have hl := exponent_lower
    have hu := exponent_upper
    rw [hn] at hl hu
    have hnl : 1 < n := by exact_mod_cast hl
    have hnu : n < 2 := by exact_mod_cast hu
    omega

end OMA.Counterexample

open scoped OMA.Counterexample

open OMA.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479007.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hp : (1 : ℝ≥0∞) ≤ param := by
    simpa [param] using (ENNReal.ofReal_le_ofReal exponent_lower.le)
  exact param_not_degree _ ((h Q nondiscrete param hp).mp transitive)
