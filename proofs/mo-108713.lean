import OMAStatements.S_mo_108713
import Mathlib

open OMA.S_mo_108713
open MeasureTheory
open scoped BigOperators

namespace OMA.Mo108713Proof

lemma coefficient_bound {n : ℕ} (f : Lp ℂ 2 (torusMeasure n)) (ξ : Fin n → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤ ∫ t, ‖f t‖ ∂(torusMeasure n) := by
  have hunit (t : UnitAddTorus (Fin n)) : ‖UnitAddTorus.mFourier (-ξ) t‖ = 1 := by
    first
    | simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
        AddCircle.fourier_apply, Circle.norm_coe, Finset.prod_const_one] <;> rfl
    | simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
        fourier_apply, Circle.norm_coe, Finset.prod_const_one]
  have hbound :
      ‖∫ t, UnitAddTorus.mFourier (-ξ) t * f t ∂(torusMeasure n)‖ ≤
        ∫ t, ‖f t‖ ∂(torusMeasure n) := by
    simpa only [smul_eq_mul, norm_mul, hunit, one_mul] using
      (norm_integral_le_integral_norm (μ := torusMeasure n)
        (fun t => UnitAddTorus.mFourier (-ξ) t • f t))
  unfold UnitAddTorus.mFourierCoeff
  exact hbound

set_option maxHeartbeats 2000000 in
lemma cutoff_bound {n : ℕ}
    (f : Lp ℂ 2 (torusMeasure n)) (g : Fin n → Lp ℂ 2 (torusMeasure n))
    (hg : ∀ (j : Fin n) (ξ : Fin n → ℤ),
      UnitAddTorus.mFourierCoeff (g j) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * UnitAddTorus.mFourierCoeff f ξ)
    (K : ℕ) :
    (∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n)) ≤
      (2 * (K : ℝ) + 1) ^ n * (∫ t, ‖f t‖ ∂(torusMeasure n)) ^ 2 +
        (∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)) / ((K : ℝ) + 1) ^ 2 := by
  classical
  let A : ℝ := ∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n)
  let L : ℝ := ∫ t, ‖f t‖ ∂(torusMeasure n)
  let B : ℝ := ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)
  let a (ξ : Fin n → ℤ) : ℝ := ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2
  let b (j : Fin n) (ξ : Fin n → ℤ) : ℝ := ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2
  let S : Finset (Fin n → ℤ) :=
    Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ))
  have hcardInt : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard : S.card = (2 * K + 1) ^ n := by
    dsimp only [S]
    rw [Pi.card_Icc]
    simp only [hcardInt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcardReal : (S.card : ℝ) = (2 * (K : ℝ) + 1) ^ n := by
    exact_mod_cast hcard
  have hsmall (ξ : Fin n → ℤ) : a ξ ≤ L ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (coefficient_bound f ξ) 2
  have hlarge (ξ : Fin n → ℤ) (hξ : ξ ∉ S) :
      a ξ * ((K : ℝ) + 1) ^ 2 ≤ ∑ j : Fin n, b j ξ := by
    obtain ⟨j, hj⟩ := not_forall.mp
      (show ¬ ∀ j : Fin n, -(K : ℤ) ≤ ξ j ∧ ξ j ≤ (K : ℤ) from
        fun h => hξ (Finset.mem_Icc.mpr ⟨fun j => (h j).1, fun j => (h j).2⟩))
    have habs : (K : ℝ) + 1 ≤ |(ξ j : ℝ)| := by
      by_cases hneg : ξ j < -(K : ℤ)
      · have hz : (K : ℤ) + 1 ≤ -ξ j := by omega
        have hr : (K : ℝ) + 1 ≤ -(ξ j : ℝ) := by exact_mod_cast hz
        exact hr.trans (neg_le_abs _)
      · have hz : (K : ℤ) + 1 ≤ ξ j := by omega
        have hr : (K : ℝ) + 1 ≤ (ξ j : ℝ) := by exact_mod_cast hz
        exact hr.trans (le_abs_self _)
    have hpi : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    have hfactor : (K : ℝ) + 1 ≤ ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ))‖ := by
      simp only [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, Complex.norm_intCast, mul_one]
      exact habs.trans (by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hpi (abs_nonneg (ξ j : ℝ))))
    have hb (i : Fin n) : 0 ≤ b i ξ := sq_nonneg _
    calc
      a ξ * ((K : ℝ) + 1) ^ 2 ≤
          a ξ * ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hfactor 2) (sq_nonneg _)
      _ = b j ξ := by
        dsimp only [a, b]
        simp only [hg j ξ, norm_mul] <;> ring
      _ ≤ ∑ i : Fin n, b i ξ :=
        Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ j)
  have hgradient (s : Finset (Fin n → ℤ)) :
      (∑ ξ ∈ s, ∑ j : Fin n, b j ξ) ≤ B := by
    rw [Finset.sum_comm]
    change (∑ j : Fin n, ∑ ξ ∈ s, b j ξ) ≤
      ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)
    apply Finset.sum_le_sum
    intro j _
    have hj : HasSum (b j) (∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)) :=
      UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin n) (g j)
    rw [← hj.tsum_eq]
    exact hj.summable.sum_le_tsum s (fun ξ _ => sq_nonneg _)
  have hf : HasSum a A := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin n) f
  change A ≤ (2 * (K : ℝ) + 1) ^ n * L ^ 2 + B / ((K : ℝ) + 1) ^ 2
  apply hasSum_le_of_sum_le hf
  intro s
  have hlow :
      (∑ ξ ∈ s.filter (fun ξ => ξ ∈ S), a ξ) ≤ (2 * (K : ℝ) + 1) ^ n * L ^ 2 := by
    calc
      (∑ ξ ∈ s.filter (fun ξ => ξ ∈ S), a ξ) ≤
          ∑ _ξ ∈ s.filter (fun ξ => ξ ∈ S), L ^ 2 :=
        Finset.sum_le_sum (fun ξ _ => hsmall ξ)
      _ ≤ ∑ _ξ ∈ S, L ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun ξ hξ => (Finset.mem_filter.mp hξ).2) (fun _ _ _ => sq_nonneg L)
      _ = (2 * (K : ℝ) + 1) ^ n * L ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardReal]
  have hhigh :
      (∑ ξ ∈ s.filter (fun ξ => ξ ∉ S), a ξ) ≤ B / ((K : ℝ) + 1) ^ 2 := by
    apply (le_div_iff₀ (show 0 < ((K : ℝ) + 1) ^ 2 by positivity)).2
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun ξ hξ =>
      hlarge ξ (Finset.mem_filter.mp hξ).2)).trans (hgradient _)
  calc
    (∑ ξ ∈ s, a ξ) =
        (∑ ξ ∈ s.filter (fun ξ => ξ ∈ S), a ξ) +
          (∑ ξ ∈ s.filter (fun ξ => ξ ∉ S), a ξ) :=
      (Finset.sum_filter_add_sum_filter_not s (fun ξ => ξ ∈ S) a).symm
    _ ≤ _ := add_le_add hlow hhigh

set_option maxHeartbeats 2000000 in
lemma optimize_cutoff {n : ℕ} (hn : 1 ≤ n) {A L B : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hcut : ∀ K : ℕ, A ≤ (2 * (K : ℝ) + 1) ^ n * L ^ 2 + B / ((K : ℝ) + 1) ^ 2) :
    (Real.sqrt A) ^ (1 + (n : ℝ) / 2) ≤ L * (72 * A + 72 * B) ^ ((n : ℝ) / 4) := by
  have henergy : 0 ≤ 72 * A + 72 * B := by positivity
  by_cases hzero : A = 0
  · have hexp : 0 < 1 + (n : ℝ) / 2 := by positivity
    calc
      (Real.sqrt A) ^ (1 + (n : ℝ) / 2) = 0 := by
        rw [hzero, Real.sqrt_zero, Real.zero_rpow (ne_of_gt hexp)]
      _ ≤ _ := mul_nonneg hL (Real.rpow_nonneg henergy _)
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hzero)
  let R : ℝ := Real.sqrt (2 * (A + B) / A)
  have hRnonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = 2 * (A + B) / A :=
    Real.sq_sqrt (div_nonneg (by positivity) hA)
  have hRone : 1 ≤ R := by
    change 1 ≤ Real.sqrt (2 * (A + B) / A)
    apply Real.one_le_sqrt.mpr
    exact (le_div_iff₀ hApos).2 (by linarith only [hA, hB])
  let K : ℕ := Nat.floor R
  have hKR : (K : ℝ) ≤ R := Nat.floor_le hRnonneg
  have hRK : R ≤ (K : ℝ) + 1 := (Nat.lt_floor_add_one R).le
  have htail : B / ((K : ℝ) + 1) ^ 2 ≤ A / 2 := by
    have hscaled : A * R ^ 2 = 2 * (A + B) := by
      rw [hRsq]
      field_simp [ne_of_gt hApos]
    have htwoB : 2 * B ≤ A * ((K : ℝ) + 1) ^ 2 := calc
      2 * B ≤ 2 * (A + B) := by linarith only [hA]
      _ = A * R ^ 2 := hscaled.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hRnonneg hRK 2) hA
    apply (div_le_iff₀ (show 0 < ((K : ℝ) + 1) ^ 2 by positivity)).2
    calc
      B = (2 * B) / 2 := by ring
      _ ≤ (A * ((K : ℝ) + 1) ^ 2) / 2 :=
        div_le_div_of_nonneg_right htwoB (by norm_num)
      _ = (A / 2) * ((K : ℝ) + 1) ^ 2 := by ring
  have hcount : (2 * (K : ℝ) + 1) ^ n ≤ (3 * R) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hKR, hRone]) n
  have hfirst : A ≤ 2 * ((3 * R) ^ n * L ^ 2) := by
    have h := (hcut K).trans
      (add_le_add (mul_le_mul_of_nonneg_right hcount (sq_nonneg L)) htail)
    linarith only [h]
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hbound : A ≤ (6 * R) ^ n * L ^ 2 := calc
    A ≤ 2 * ((3 * R) ^ n * L ^ 2) := hfirst
    _ ≤ (2 : ℝ) ^ n * ((3 * R) ^ n * L ^ 2) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = (6 * R) ^ n * L ^ 2 := by
      rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * (3 * R) = 6 * R by ring]
  have hbaseNonneg : 0 ≤ 6 * R := by positivity
  have hpower : ((6 * R) ^ ((n : ℝ) / 2)) ^ (2 : ℕ) = (6 * R) ^ n := calc
    _ = ((6 * R) ^ ((n : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_two _).symm
    _ = (6 * R) ^ (((n : ℝ) / 2) * 2) := (Real.rpow_mul hbaseNonneg _ _).symm
    _ = (6 * R) ^ n := by
      rw [show (n : ℝ) / 2 * 2 = (n : ℝ) by ring, Real.rpow_natCast]
  have hroot : Real.sqrt A ≤ L * (6 * R) ^ ((n : ℝ) / 2) := by
    have hright : 0 ≤ L * (6 * R) ^ ((n : ℝ) / 2) :=
      mul_nonneg hL (Real.rpow_nonneg hbaseNonneg _)
    have hsquare : A ≤ (L * (6 * R) ^ ((n : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, hpower, mul_comm (L ^ 2)]
      exact hbound
    simpa only [Real.sqrt_sq hright] using Real.sqrt_le_sqrt hsquare
  have hbase : Real.sqrt A * (6 * R) = Real.sqrt (72 * A + 72 * B) := by
    have hsquare : (Real.sqrt A * (6 * R)) ^ 2 = 72 * A + 72 * B := by
      rw [mul_pow, Real.sq_sqrt hA, mul_pow, hRsq]
      field_simp [ne_of_gt hApos] <;> ring
    rw [← hsquare, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg A) hbaseNonneg)]
  rw [Real.rpow_add (Real.sqrt_pos.2 hApos), Real.rpow_one]
  calc
    Real.sqrt A * (Real.sqrt A) ^ ((n : ℝ) / 2) ≤
        (L * (6 * R) ^ ((n : ℝ) / 2)) * (Real.sqrt A) ^ ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg (Real.sqrt_nonneg A) _)
    _ = L * (Real.sqrt A * (6 * R)) ^ ((n : ℝ) / 2) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg A) hbaseNonneg]
      ring
    _ = L * (72 * A + 72 * B) ^ ((n : ℝ) / 4) := by
      rw [hbase, show (n : ℝ) / 4 = ((n : ℝ) / 2) / 2 by ring,
        Real.rpow_div_two_eq_sqrt _ henergy]

end OMA.Mo108713Proof

theorem OMA.solution : type_of% @OMA.S_mo_108713.main := by
  intro n hn
  refine ⟨72, 72, by norm_num, by norm_num, ?_⟩
  intro f g hg
  apply OMA.Mo108713Proof.optimize_cutoff hn
  · exact integral_nonneg (fun t => sq_nonneg ‖f t‖)
  · exact integral_nonneg (fun t => norm_nonneg (f t))
  · exact Finset.sum_nonneg (fun j _ => integral_nonneg (fun t => sq_nonneg ‖g j t‖))
  · exact OMA.Mo108713Proof.cutoff_bound f g hg
