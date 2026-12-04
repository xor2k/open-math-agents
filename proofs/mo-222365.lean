import OMAStatements.S_mo_222365
import Mathlib

open OMA.S_mo_222365

private lemma diag_b {K : Type*} [Field K] (q : K) : b q q = 0 := by
  simp [b, R2]

private lemma diag_original {K : Type*} [Field K] (q : K) (f : K → K) :
    original q f q = R0 q q + a q q * f q + c q q * f (2*q^2) := by
  simp [original, diag_b]

private lemma lin_coeff_mul (i : Fin 2) (f g : Series) :
    MvPowerSeries.coeff (Finsupp.single i 1) (f*g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single i 1) g +
      MvPowerSeries.coeff (Finsupp.single i 1) f * MvPowerSeries.constantCoeff g := by
  classical
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, h]
  simp [Finsupp.single_zero]

private lemma series_impossible : ¬ ∃ f : Series, BadFirstSeries f := by
  rintro ⟨f, hf⟩
  unfold BadFirstSeries at hf
  have hz := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)) hf
  have hq := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) hf
  have h01 : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single 1 1 := by
    intro h
    have hh := DFunLike.congr_fun h (0 : Fin 2)
    norm_num [Finsupp.single_apply] at hh
  have hthree : ∀ x : Series, 3*x = x+x+x := by
    intro x
    ring
  norm_num [two_mul, hthree, lin_coeff_mul, Z, Q, denominator0, numerator0, r0Denominator,
    r0Numerator, pow_two, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one, h01, Ne.symm h01] at hz hq
  linarith

private lemma order_zero_of_cc (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    f.order = 0 := by
  have hne : f ≠ 0 := by
    intro h
    exact hf (by simp [h])
  simpa [PowerSeries.order, hne] using hf

private lemma series_orders : badDenominatorSeries.order = 2 ∧ goodDenominatorSeries.order = 0 := by
  have hg : goodDenominatorSeries.order = 0 := by
    apply order_zero_of_cc
    simp [goodDenominatorSeries]
  have hb : (((1-2*PowerSeries.X^2) *
        ((1-2*PowerSeries.X)*(1-3*PowerSeries.X^2))⁻¹ : PowerSeries ℚ)).order = 0 := by
    apply order_zero_of_cc
    simp
  refine ⟨?_, hg⟩
  unfold badDenominatorSeries
  rw [PowerSeries.order_mul, hb, add_zero]
  simp [PowerSeries.order_pow]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_222365.main := by
  refine ⟨?_, ?_, series_impossible, series_orders⟩
  · intro K _ q hq
    rcases hq with ⟨hq, h1, h2, h3, h4, h5⟩
    have hm : q - 2*q ≠ 0 := by simpa [show q - 2*q = -q by ring] using neg_ne_zero.mpr hq
    have hd : 1-2*q*q ≠ 0 := by convert h4 using 1 <;> ring
    have hreg : RegularAt q q := ⟨h1, hm, hd⟩
    have ha : a q q = q/(1-2*q) := by
      unfold a R1
      field_simp
    have had : 1-a q q = (1-3*q)/(1-2*q) := by
      rw [ha]
      apply (eq_div_iff h2).2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ h2]
      ring
    have hc : c q q = -q^2*((1-2*q^2)/((1-2*q)*(1-3*q^2))) := by
      unfold c R3
      rw [show q-2*q = -q by ring]
      field_simp
      <;> ring
    have han : 1-a q q ≠ 0 := by
      rw [had]
      exact div_ne_zero h5 h2
    have hcn : c q q ≠ 0 := by
      rw [hc]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq))
        (div_ne_zero h4 (mul_ne_zero h2 h3))
    have hres (f : K → K) (z : K) :
        bad q f z - original q f z = (c z q / c q q)*(f q-original q f q) ∧
        good q f z - original q f z = (a z q / (1-a q q))*(original q f q-f q) ∧
        repaired q f z = original q f z := by
      have hh := diag_original q f
      constructor
      · rw [hh]
        unfold bad original
        field_simp [hcn]
        <;> ring
      constructor
      · rw [hh]
        unfold good original
        field_simp [han]
        <;> ring
      · unfold repaired
        rw [hh]
        unfold original
        field_simp [hcn]
        <;> ring
    have hbad (f : K → K) : bad q f q = f q := by
      have hh := (hres f q).1
      rw [div_self hcn, one_mul] at hh
      linear_combination hh
    refine ⟨⟨ha, had, hc⟩, fun f z _ => hres f z, ?_, ?_, ?_, ?_⟩
    · intro f n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', hbad, ih]
    · intro f hf z hz
      have hh := (hres f z).1
      rw [hf z hz, hf q hreg, sub_self, mul_zero] at hh
      exact sub_eq_zero.mp hh
    · intro f
      constructor
      · intro hf
        have hh := (hres f q).2.1
        rw [hf q hreg] at hh
        have hdiag : original q f q = f q := by
          apply (sub_eq_zero.mp ?_)
          field_simp [han] at hh
          linear_combination -hh
        intro z hz
        have hz' := (hres f z).2.1
        rw [hf z hz, hdiag, sub_self, mul_zero] at hz'
        exact (sub_eq_zero.mp hz').symm
      · intro hf z hz
        have hh := (hres f z).2.1
        rw [hf z hz, hf q hreg, sub_self, mul_zero] at hh
        exact sub_eq_zero.mp hh
    · intro z hz
      rcases hz with ⟨hz1, hz2, hz3⟩
      have hdenz : r0Denominator z q ≠ 0 :=
        mul_ne_zero (mul_ne_zero h3 hz1) hz3
      have hdenq : r0Denominator q q ≠ 0 :=
        mul_ne_zero (mul_ne_zero h3 h1) hd
      have hratio : c z q / c q q = -q / (z-2*q) := by
        apply (div_eq_iff hcn).2
        rw [hc]
        unfold c R3
        field_simp [hq, h2, h3, hz2]
        <;> ring
      have hzero : bad q (fun _ => 0) z =
          R0 z q + (q / (z-2*q)) * R0 q q := by
        have hh := (hres (fun _ => 0) z).1
        simp only [original, mul_zero, add_zero, zero_sub, hratio] at hh
        rw [neg_div, neg_mul_neg] at hh
        exact sub_eq_iff_eq_add'.mp hh
      rw [hzero]
      unfold R0
      field_simp
      <;> ring
  · intro q hq hq'
    have hq2 : q^2 < 1/16 := by nlinarith [mul_pos hq (sub_pos.mpr hq'), sq_nonneg (q-1/4)]
    refine ⟨ne_of_gt hq, ne_of_gt ?_, ne_of_gt ?_, ne_of_gt ?_, ne_of_gt ?_, ne_of_gt ?_⟩ <;> linarith
