import OMAStatements.S_mo_485657

namespace OMA.Mo485657Counterexample

open Filter
open scoped Topology BigOperators
open OMA.S_mo_485657

universe u

private abbrev F := ULift.{u} (ZMod 2)

private theorem point_bot (P : ClosedPoint F) : P.val = ⊥ :=
  (Ideal.eq_bot_or_top P.val).resolve_right P.property.ne_top

local instance : Unique (ClosedPoint F) where
  default := ⟨⊥, Ideal.bot_isMaximal⟩
  uniq P := Subtype.ext (point_bot P)

private theorem residue_two (P : ClosedPoint F) : residueSize P = 2 := by
  unfold residueSize
  rw [point_bot P, Nat.card_congr (RingEquiv.quotientBot F).toEquiv,
    Nat.card_congr (ULift.ringEquiv : F ≃+* ZMod 2).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

private theorem factorial_one (n : ℕ) : bhargavaFactorial F n = 1 := by
  have h : factorialIdeal F n = ⊤ := by
    rw [factorialIdeal, finprod_unique, if_pos (point_bot _), Ideal.one_eq_top]
  rw [bhargavaFactorial, h, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, inferInstance⟩

private theorem coefficient_nonneg (n : ℕ) : 0 ≤ dirichletCoefficient F n := by
  classical
  rw [dirichletCoefficient, finsum_unique]
  exact Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

private theorem rank_zero : rankDifference F.{u} = 0 := by
  have : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [ZMod.card_units])
  let e := Units.mapEquiv (ULift.ringEquiv : F.{u} ≃+* ZMod 2).toMulEquiv
  have : Subsingleton (Additive F.{u}ˣ) := e.injective.subsingleton
  simp [rankDifference]

private noncomputable def denominator (s : ℂ) : ℂ := 1 - (2 : ℂ) ^ (-s)

private theorem denominator_analytic (s : ℂ) : AnalyticAt ℂ denominator s := by
  unfold denominator
  simp only [Complex.cpow_def_of_ne_zero (show (2 : ℂ) ≠ 0 by norm_num)]
  fun_prop

private theorem denominator_ne_zero {s : ℂ} (hs : 0 < s.re) : denominator s ≠ 0 := by
  have h : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
    change ‖((2 : ℝ) : ℂ) ^ (-s)‖ < 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  intro he
  unfold denominator at he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact (lt_irrefl _ h)

private theorem no_order {Z : ℂ → ℂ} (hZ : IsArithmeticZeta F Z)
    {s : ℂ} (hs : 0 < s.re) : meromorphicOrderAt Z s = 0 := by
  let model : ℂ → ℂ := fun z => (denominator z)⁻¹
  have hm : Meromorphic model := fun z => (denominator_analytic z).meromorphicAt.inv
  have he {z : ℂ} (hz : 1 < z.re) : Z z = model z := by
    have hp := hZ.2 z hz
    simp only [residue_two, Nat.cast_ofNat] at hp
    exact hp.unique (hasProd_unique _)
  have htwo : meromorphicOrderAt (fun z => Z z - model z) (2 : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have hev : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re := hnhds
    exact (hev.filter_mono nhdsWithin_le_nhds).mono
      (fun z hz => sub_eq_zero.mpr (he hz))
  have hsTop : meromorphicOrderAt (fun z => Z z - model z) s = ⊤ := by
    by_contra hn
    exact ((hZ.1.sub hm).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ s) (Set.mem_univ (2 : ℂ)) hn) htwo
  have heq : Z =ᶠ[𝓝[≠] s] model :=
    (meromorphicOrderAt_eq_top_iff.mp hsTop).mono (fun z hz => sub_eq_zero.mp hz)
  rw [meromorphicOrderAt_congr heq]
  have ha : AnalyticAt ℂ model s := (denominator_analytic s).inv (denominator_ne_zero hs)
  rw [ha.meromorphicOrderAt_eq, (ha.analyticOrderAt_eq_zero).mpr]
  · simp
  · exact inv_ne_zero (denominator_ne_zero hs)

private theorem zero_sum {Z : ℂ → ℂ} (hZ : IsArithmeticZeta F Z) (n : ℕ) (T : ℝ) :
    zerosUpTo Z n T = 0 := by
  classical
  unfold zerosUpTo
  apply finsum_eq_zero_of_forall_eq_zero
  intro s
  by_cases hs : 0 < s.re
  · simp [no_order hZ hs]
  · simp [hs]

end OMA.Mo485657Counterexample

open Filter
open scoped Topology
open OMA.S_mo_485657 OMA.Mo485657Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485657.main) := by
  intro h
  let D := F
  have : Algebra.FiniteType ℤ D :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ D)
      (ULift.ringEquiv.symm.surjective.comp (ZMod.intCast_surjective (n := 2)))
  obtain ⟨Z, S, g, C, hZ, hS, hlim⟩ := h D
  have hS0 (n : ℕ) (hn : 0 < n) : S n = 0 := by
    refine tendsto_nhds_unique (hS n hn) ?_
    have he : zerosUpTo Z n = fun _ => 0 := funext (zero_sum hZ n)
    rw [he]
    exact tendsto_const_nhds
  let a := 1 + g - Real.eulerMascheroniConstant
  let B := dirichletCoefficient D
  have hlim' : Tendsto (fun n : ℕ =>
      ‖((n : ℂ) ^ n * Complex.exp (↑(-a * n + (B n + C) / 2)))⁻¹‖) atTop (𝓝 1) := by
    have hnorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝 1) (𝓝 ‖(1 : ℂ)‖) :=
      continuous_norm.continuousAt
    rw [norm_one] at hnorm
    apply hnorm.comp (hlim.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hf : bhargavaFactorial D n = 1 := factorial_one n
    have hr : rankDifference D = 0 := rank_zero
    rw [hf, hr, Real.rpow_zero, hS0 n hn, sub_zero]
    simp only [Nat.cast_one, Complex.ofReal_one, one_mul, one_div, a, B]
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.exp (a + 1) < (n : ℝ) ∧ 1 - C / 2 < (n : ℝ) :=
    (hnat.eventually (eventually_gt_atTop _)).and (hnat.eventually (eventually_gt_atTop _))
  have hnear := hlim'.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨n, ⟨hn₁, hn₂⟩, hnear⟩ := (hlarge.and hnear).exists
  have hn : (0 : ℝ) < n := (Real.exp_pos _).trans hn₁
  have hlog : a + 1 < Real.log n := by
    rw [← Real.log_exp (a + 1)]
    exact Real.strictMonoOn_log (Real.exp_pos _) hn hn₁
  have hexp : 1 < (n : ℝ) * Real.log n + (-a * n + (B n + C) / 2) := by
    have hmul := mul_lt_mul_of_pos_left hlog hn
    have hB : 0 ≤ B n := coefficient_nonneg n
    linarith
  have hbig : 2 < (n : ℝ) ^ n * Real.exp (-a * n + (B n + C) / 2) := by
    rw [show (n : ℝ) ^ n * Real.exp (-a * n + (B n + C) / 2) =
        Real.exp ((n : ℝ) * Real.log n + (-a * n + (B n + C) / 2)) by
      rw [Real.exp_add ((n : ℝ) * Real.log n), Real.exp_nat_mul, Real.exp_log hn]]
    have h₁ := Real.add_one_le_exp (1 : ℝ)
    have h₂ := Real.exp_lt_exp.mpr hexp
    linarith
  simp only [norm_inv, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_exp,
    Complex.ofReal_re] at hnear
  have hwrong := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2)
    (lt_trans (by norm_num) hbig)).mp (by simpa only [one_div] using hnear)
  exact (not_lt_of_ge hbig.le) hwrong
