import OMAStatements.S_mo_301487

namespace OMA.Mo301487

open Polynomial
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The subring of series whose coefficients have a geometric bound. -/
private def convergent : Subring ℚ_[p]⟦X⟧ where
  carrier := {f | ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ B ^ (n + 1)}
  zero_mem' := ⟨1, le_rfl, by simp⟩
  one_mem' := ⟨1, le_rfl, fun n => by
    by_cases h : n = 0 <;> simp [PowerSeries.coeff_one, h]⟩
  neg_mem' := by
    rintro f ⟨B, hB, hf⟩
    exact ⟨B, hB, fun n => by simpa using hf n⟩
  add_mem' := by
    rintro f g ⟨B, hB, hf⟩ ⟨D, hD, hg⟩
    refine ⟨max B D, hB.trans (le_max_left _ _), fun n => ?_⟩
    rw [map_add]
    exact (Padic.nonarchimedean _ _).trans (max_le
      ((hf n).trans (pow_le_pow_left₀ (zero_le_one.trans hB) (le_max_left _ _) _))
      ((hg n).trans (pow_le_pow_left₀ (zero_le_one.trans hD) (le_max_right _ _) _)))
  mul_mem' := by
    rintro f g ⟨B, hB, hf⟩ ⟨D, hD, hg⟩
    have hBD : 1 ≤ B * D := one_le_mul_of_one_le_of_one_le hB hD
    refine ⟨B * D, hBD, fun n => ?_⟩
    rw [PowerSeries.coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro ij hij
    obtain ⟨i, j⟩ := ij
    have heq : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [norm_mul, mul_pow]
    apply mul_le_mul
    · exact (hf i).trans (pow_le_pow_right₀ hB (by omega))
    · exact (hg j).trans (pow_le_pow_right₀ hD (by omega))
    · exact norm_nonneg _
    · positivity

private theorem mem_convergent_of_norm_le_one {f : ℚ_[p]⟦X⟧}
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) : f ∈ convergent p :=
  ⟨1, le_rfl, fun n => by simpa using hf n⟩

private theorem polynomial_convergent (P : Polynomial ℚ_[p]) : (P : ℚ_[p]⟦X⟧) ∈ convergent p := by
  obtain ⟨M, hM⟩ := (P.support.finite_toSet.image (fun i => ‖P.coeff i‖)).bddAbove
  refine ⟨max 1 M, le_max_left _ _, fun n => ?_⟩
  rw [Polynomial.coeff_coe]
  by_cases hn : n ∈ P.support
  · exact (hM ⟨n, hn, rfl⟩).trans ((le_max_right _ _).trans
      (le_self_pow₀ (le_max_left _ _) (by omega)))
  · rw [Polynomial.notMem_support_iff.mp hn, norm_zero]
    positivity

private theorem shift_convergent {f g : ℚ_[p]⟦X⟧} (k : ℕ)
    (hf : f ∈ convergent p) (h : f = PowerSeries.X ^ k * g) : g ∈ convergent p := by
  obtain ⟨B, hB, hb⟩ := hf
  refine ⟨B ^ (k + 1), one_le_pow₀ hB, fun n => ?_⟩
  have heq : PowerSeries.coeff (n + k) f = PowerSeries.coeff n g := by
    rw [h, PowerSeries.coeff_X_pow_mul]
  rw [← heq, ← pow_mul]
  refine (hb (n + k)).trans (pow_le_pow_right₀ hB ?_)
  calc
    n + k + 1 = k + 1 + n := by omega
    _ ≤ k + 1 + (k + 1) * n := by gcongr; exact Nat.le_mul_of_pos_left n (by omega)
    _ = (k + 1) * (n + 1) := by ring

private theorem one_lt_prime : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

private theorem coeff_rescale_norm (f : ℚ_[p]⟦X⟧) (r n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.rescale ((p : ℚ_[p]) ^ r) f)‖ =
      (((p : ℝ) ^ r) ^ n)⁻¹ * ‖PowerSeries.coeff n f‖ := by
  simp only [PowerSeries.coeff_rescale, norm_mul, norm_pow, Padic.norm_p, inv_pow]

private noncomputable def integralSeries (p : ℕ) [Fact p.Prime] : Subring ℚ_[p]⟦X⟧ :=
  (PowerSeries.map (PadicInt.subring p).subtype).range

private theorem mem_integral_series {f : ℚ_[p]⟦X⟧} :
    f ∈ (integralSeries p) ↔ ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ 1 := by
  constructor
  · rintro ⟨g, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n g).property
  · intro h
    exact ⟨f.toSubring (PadicInt.subring p) h, PowerSeries.map_toSubring f _ h⟩

/-- When every coefficient of a polynomial is divisible by the series variable,
the coefficient of degree `n` of its evaluation uses only degrees below `n` of the input. -/
private theorem fixedPoint_integral {P : Polynomial ℚ_[p]⟦X⟧} {f : ℚ_[p]⟦X⟧}
    (hP : ∀ i, P.coeff i ∈ (integralSeries p))
    (hzero : ∀ i, PowerSeries.constantCoeff (P.coeff i) = 0)
    (hf : P.eval f = f) : f ∈ (integralSeries p) := by
  obtain ⟨Q, hQ⟩ := (Polynomial.C_dvd_iff_dvd_coeff PowerSeries.X P).mpr fun i =>
    PowerSeries.X_dvd_iff.mpr (hzero i)
  apply mem_integral_series.mpr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let T : ℚ_[p]⟦X⟧ := PowerSeries.trunc n f
    have hT : T ∈ (integralSeries p) := by
      apply mem_integral_series.mpr
      intro i
      by_cases hi : i < n <;> simp [T, Polynomial.coeff_coe, PowerSeries.coeff_trunc, hi, ih]
    have hPT : P.eval T ∈ (integralSeries p) := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum]
      exact Subring.sum_mem (integralSeries p) fun i _ => Subring.mul_mem (integralSeries p) (hP i) (Subring.pow_mem (integralSeries p) hT i)
    have hdiv : PowerSeries.X ^ n ∣ f - T := by
      refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff (i + n) f), ?_⟩
      exact sub_eq_of_eq_add (PowerSeries.eq_X_pow_mul_shift_add_trunc n f)
    have hdiff : PowerSeries.X ^ (n + 1) ∣ P.eval f - P.eval T := by
      rw [hQ, eval_mul, eval_mul, eval_C, eval_C, ← mul_sub, pow_succ, mul_comm (PowerSeries.X ^ n) PowerSeries.X]
      exact mul_dvd_mul_left PowerSeries.X (hdiv.trans (Polynomial.sub_dvd_eval_sub f T Q))
    have heq : PowerSeries.coeff n f = PowerSeries.coeff n (P.eval T) := by
      have h := PowerSeries.X_pow_dvd_iff.mp hdiff n (Nat.lt_succ_self n)
      simpa only [map_sub, hf, sub_eq_zero] using h
    rw [heq]
    exact mem_integral_series.mp hPT n

/-- A fixed point of a polynomial with convergent coefficients vanishing at zero
is convergent. Rescaling makes all the coefficients integral at once. -/
private theorem fixedPoint_convergent {P : Polynomial ℚ_[p]⟦X⟧} {f : ℚ_[p]⟦X⟧}
    (hP : ∀ i, P.coeff i ∈ (convergent p))
    (hzero : ∀ i, PowerSeries.constantCoeff (P.coeff i) = 0)
    (hf : P.eval f = f) : f ∈ (convergent p) := by
  classical
  have hbound (i : ℕ) : ∃ B : ℝ, 1 ≤ B ∧
      ∀ n, ‖PowerSeries.coeff n (P.coeff i)‖ ≤ B ^ (n + 1) := hP i
  choose B hB hb using hbound
  obtain ⟨M, hM⟩ := (P.support.finite_toSet.image B).bddAbove
  let L : ℝ := max 1 M
  have hL : 1 ≤ L := le_max_left _ _
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (L ^ 2) (one_lt_prime (p := p))
  have hR : 1 ≤ (p : ℝ) ^ r := one_le_pow₀ (one_lt_prime (p := p)).le
  let s := PowerSeries.rescale ((p : ℚ_[p]) ^ r)
  have hscaled (i : ℕ) : (P.map s).coeff i ∈ (integralSeries p) := by
    rw [Polynomial.coeff_map, mem_integral_series]
    intro n
    by_cases hn : n = 0
    · subst n
      simp [s, PowerSeries.coeff_zero_eq_constantCoeff_apply, hzero i]
    by_cases hi : i ∈ P.support
    · change ‖PowerSeries.coeff n (PowerSeries.rescale ((p : ℚ_[p]) ^ r) (P.coeff i))‖ ≤ 1
      rw [coeff_rescale_norm, inv_mul_le_iff₀ (by positivity), mul_one]
      have hiL : B i ≤ L := (hM ⟨i, hi, rfl⟩).trans (le_max_right _ _)
      calc
        ‖PowerSeries.coeff n (P.coeff i)‖ ≤ B i ^ (n + 1) := hb i n
        _ ≤ L ^ (n + 1) := pow_le_pow_left₀ (zero_le_one.trans (hB i)) hiL _
        _ ≤ L ^ (2 * n) := pow_le_pow_right₀ hL (by omega)
        _ = (L ^ 2) ^ n := pow_mul _ _ _
        _ ≤ ((p : ℝ) ^ r) ^ n := pow_le_pow_left₀ (by positivity) hr.le _
    · simp [Polynomial.notMem_support_iff.mp hi]
  have hscaled_zero (i : ℕ) : PowerSeries.constantCoeff ((P.map s).coeff i) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_map]
    simp [s, PowerSeries.coeff_zero_eq_constantCoeff_apply, hzero i]
  have hscaled_eval : (P.map s).eval (s f) = s f := by
    rw [Polynomial.eval_map_apply, hf]
  have hint := mem_integral_series.mp (fixedPoint_integral hscaled hscaled_zero hscaled_eval)
  refine ⟨(p : ℝ) ^ r, hR, fun n => ?_⟩
  have hn := hint n
  change ‖PowerSeries.coeff n (PowerSeries.rescale ((p : ℚ_[p]) ^ r) f)‖ ≤ 1 at hn
  rw [coeff_rescale_norm, inv_mul_le_iff₀ (by positivity), mul_one] at hn
  exact hn.trans (pow_le_pow_right₀ hR (Nat.le_succ n))

private theorem polynomial_decomposition {R : Type*} [CommRing R] (P : Polynomial R) :
    P = C (P.coeff 0) + X * C (P.coeff 1) + X ^ 2 * P.divX.divX := by
  calc
    P = X * P.divX + C (P.coeff 0) := (X_mul_divX_add P).symm
    _ = _ := by
      conv_lhs => rw [← X_mul_divX_add P.divX, coeff_divX]
      ring

set_option maxHeartbeats 1000000 in
/-- The implicit-function argument suggested by Laurent Berger on MathOverflow 301487.
Truncation beyond the order of the derivative makes the equation for the tail
linear modulo the series variable. -/
private theorem root_convergent_of_derivative {F : ℚ_[p]⟦X⟧} (P : Polynomial (convergent p))
    (hroot : (P.map (Subring.subtype (convergent p))).eval F = 0)
    (hderiv : (P.map (Subring.subtype (convergent p))).derivative.eval F ≠ 0) : F ∈ (convergent p) := by
  let j : (convergent p) →+* ℚ_[p]⟦X⟧ := Subring.subtype (convergent p)
  let D := (P.map j).derivative
  let d := (D.eval F).order.toNat
  let m := d + 1
  let T : (convergent p) := ⟨PowerSeries.trunc (m + 1) F, polynomial_convergent _⟩
  let U : ℚ_[p]⟦X⟧ := PowerSeries.X * PowerSeries.mk (fun i => PowerSeries.coeff (i + (m + 1)) F)
  have hF : F = PowerSeries.X ^ m * U + j T := by
    dsimp only [U]
    rw [← mul_assoc, ← pow_succ]
    exact PowerSeries.eq_X_pow_mul_shift_add_trunc (m + 1) F
  have hUzero : PowerSeries.constantCoeff U = 0 := by simp [U]
  let L := P.taylor T
  have hL₁ : j (L.coeff 1) = D.eval (j T) := by
    dsimp only [D, L]
    rw [derivative_map, eval_map_apply, taylor_coeff_one]
  have hdiff : PowerSeries.X ^ m ∣ D.eval F - j (L.coeff 1) := by
    rw [hL₁]
    exact (show PowerSeries.X ^ m ∣ F - j T from ⟨U, sub_eq_of_eq_add hF⟩).trans
      (Polynomial.sub_dvd_eval_sub F (j T) D)
  have hcoeff (i : ℕ) (hi : i < m) :
      PowerSeries.coeff i (j (L.coeff 1)) = PowerSeries.coeff i (D.eval F) := by
    have h := PowerSeries.X_pow_dvd_iff.mp hdiff i hi
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have hdivB : PowerSeries.X ^ d ∣ j (L.coeff 1) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    exact (hcoeff i (hi.trans (Nat.lt_succ_self d))).trans
      (PowerSeries.coeff_of_lt_order_toNat i hi)
  obtain ⟨b, hb⟩ := hdivB
  let B : (convergent p) := ⟨b, shift_convergent d (L.coeff 1).2 hb⟩
  have hb₀ : PowerSeries.constantCoeff (j B) ≠ 0 := by
    have heq : PowerSeries.constantCoeff (j B) = PowerSeries.coeff d (j (L.coeff 1)) := by
      calc
        PowerSeries.constantCoeff (j B) = PowerSeries.coeff (0 + d) (PowerSeries.X ^ d * b) := by
          rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
          rfl
        _ = _ := by rw [zero_add, ← hb]
    rw [heq, hcoeff d (Nat.lt_succ_self d)]
    exact PowerSeries.coeff_order hderiv
  let H := L.divX.divX
  let v := H.eval₂ j (PowerSeries.X ^ m * U)
  have hrootL : L.eval₂ j (PowerSeries.X ^ m * U) = 0 := by
    dsimp only [L]
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_taylor, Polynomial.taylor_eval, ← hF]
    exact hroot
  have hlinear :
      j (L.coeff 0) + (PowerSeries.X ^ m * U) * j (L.coeff 1) + (PowerSeries.X ^ m * U) ^ 2 * v = 0 := by
    have h := congrArg (Polynomial.eval₂ j (PowerSeries.X ^ m * U)) (polynomial_decomposition L)
    simpa only [hrootL, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, H, v] using h.symm
  let a := -(U * j B + PowerSeries.X * U ^ 2 * v)
  have hξ : ((PowerSeries.X : ℚ_[p]⟦X⟧) ^ m) ^ 2 = PowerSeries.X ^ (m + d) * PowerSeries.X := by
    rw [← pow_mul, ← pow_succ]
    have hm : m * 2 = m + d + 1 := by dsimp [m]; omega
    rw [hm]
  have ha : j (L.coeff 0) = PowerSeries.X ^ (m + d) * a := by
    calc
      j (L.coeff 0) = -((PowerSeries.X ^ m * U) * j (L.coeff 1) + (PowerSeries.X ^ m * U) ^ 2 * v) := by
        linear_combination hlinear
      _ = _ := by
        rw [hb, mul_pow, hξ, pow_add (PowerSeries.X : ℚ_[p]⟦X⟧) m d]
        change -((PowerSeries.X ^ m * U) * (PowerSeries.X ^ d * b) + (PowerSeries.X ^ m * PowerSeries.X ^ d * PowerSeries.X) * U ^ 2 * v) =
          (PowerSeries.X ^ m * PowerSeries.X ^ d) * -(U * b + PowerSeries.X * U ^ 2 * v)
        ring
  let A : (convergent p) := ⟨a, shift_convergent (m + d) (L.coeff 0).2 ha⟩
  let μ : (convergent p) := ⟨PowerSeries.C (PowerSeries.constantCoeff (j B))⁻¹, by
    simpa only [Polynomial.coe_C] using
      polynomial_convergent (C (PowerSeries.constantCoeff (j B))⁻¹)⟩
  let x : (convergent p) := ⟨PowerSeries.X, by
    simpa only [Polynomial.coe_X] using polynomial_convergent (X : Polynomial ℚ_[p])⟩
  have hjA : j A = a := rfl
  have hjx : j x = PowerSeries.X := rfl
  let R : Polynomial (convergent p) := C (-μ * A) + C (1 - μ * B) * X +
    C (-μ * x) * X ^ 2 * H.comp (C (x ^ m) * X)
  have hR_eval : (R.map j).eval U = U := by
    rw [Polynomial.eval_map]
    simp only [R, Polynomial.eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
      Polynomial.eval₂_comp, eval₂_neg, eval₂_sub, eval₂_one, map_mul, map_one, map_sub,
      map_neg, map_pow, hjA, hjx,
      ← show v = H.eval₂ j (PowerSeries.X ^ m * U) from rfl]
    dsimp only [a]
    ring
  let c := PowerSeries.constantCoeff.comp j
  have hcA : c (-μ * A) = 0 := by
    change PowerSeries.constantCoeff (j (-μ * A)) = 0
    have ha₀ : PowerSeries.constantCoeff a = 0 := by
      simp [a, hUzero]
    simp only [map_mul, map_neg, hjA, ha₀, mul_zero]
  have hcB : c (1 - μ * B) = 0 := by
    change PowerSeries.constantCoeff (j (1 - μ * B)) = 0
    simp only [map_sub, map_one, map_mul]
    change 1 - PowerSeries.constantCoeff (PowerSeries.C (PowerSeries.constantCoeff (j B))⁻¹) *
      PowerSeries.constantCoeff (j B) = 0
    rw [PowerSeries.constantCoeff_C, inv_mul_cancel₀ hb₀, sub_self]
  have hcx : c (-μ * x) = 0 := by
    change PowerSeries.constantCoeff (j (-μ * x)) = 0
    simp only [map_mul, map_neg, hjx, PowerSeries.constantCoeff_X, mul_zero]
  have hR_zero : R.map c = 0 := by
    simp only [R, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hcA, hcB, hcx,
      Polynomial.C_0, zero_mul, add_zero]
  have hRcoeff (i : ℕ) : (R.map j).coeff i ∈ (convergent p) := by
    rw [Polynomial.coeff_map]
    exact (R.coeff i).2
  have hRconst (i : ℕ) : PowerSeries.constantCoeff ((R.map j).coeff i) = 0 := by
    simpa only [Polynomial.coeff_map, c, RingHom.comp_apply, Polynomial.coeff_zero] using
      congrArg (fun Q : Polynomial ℚ_[p] => Q.coeff i) hR_zero
  have hU := fixedPoint_convergent hRcoeff hRconst hR_eval
  rw [hF]
  exact Subring.add_mem (convergent p) (Subring.mul_mem (convergent p) (Subring.pow_mem (convergent p) x.2 m) hU) T.2

private theorem integral_convergent (F : ℚ_[p]⟦X⟧)
    (hF : (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])).IsIntegralElem F) : F ∈ (convergent p) := by
  classical
  let i := PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
  have hi (f : PowerSeries ℤ_[p]) : i f ∈ (convergent p) := by
    apply mem_convergent_of_norm_le_one
    intro n
    rw [PowerSeries.coeff_map, PadicInt.algebraMap_apply]
    exact (PowerSeries.coeff n f).property
  let j := i.codRestrict (convergent p) hi
  obtain ⟨P₀, hMonic, hroot₀⟩ := hF
  have hex : ∃ n : ℕ, ∃ P : Polynomial (convergent p), P.natDegree = n ∧ P ≠ 0 ∧
      (P.map (Subring.subtype (convergent p))).eval F = 0 := by
    refine ⟨(P₀.map j).natDegree, P₀.map j, rfl, (hMonic.map j).ne_zero, ?_⟩
    rw [Polynomial.map_map, Polynomial.eval_map]
    exact hroot₀
  obtain ⟨P, hPdeg, hne, hroot⟩ := Nat.find_spec hex
  have hdeg : P.natDegree ≠ 0 := by
    intro hz
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hz
    have hc : P.coeff 0 = 0 := by
      rw [hC, Polynomial.map_C, Polynomial.eval_C] at hroot
      exact Subtype.ext hroot
    exact hne (hC.trans (by rw [hc, Polynomial.C_0]))
  apply root_convergent_of_derivative P hroot
  intro hderiv
  let : CharZero (convergent p) :=
    (PowerSeries.constantCoeff.comp (Subring.subtype (convergent p))).charZero
  have hmin : Nat.find hex ≤ P.derivative.natDegree := by
    apply Nat.find_min' hex
    refine ⟨P.derivative, rfl, Polynomial.derivative_ne_zero.mpr hdeg, ?_⟩
    simpa only [Polynomial.derivative_map] using hderiv
  exact (not_le_of_gt (Polynomial.natDegree_derivative_lt hdeg)) (hPdeg.trans_le hmin)

private theorem bounded_of_convergent {F : ℚ_[p]⟦X⟧} (hF : F ∈ (convergent p)) :
    ∃ r : ℕ, BddAbove (Set.range fun n : ℕ =>
      (p : ℝ) ^ (-((r : ℤ) * n)) * ‖PowerSeries.coeff n F‖) := by
  obtain ⟨B, hB, hbound⟩ := hF
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt B (one_lt_prime (p := p))
  refine ⟨r, B, ?_⟩
  rintro _ ⟨n, rfl⟩
  change (p : ℝ) ^ (-((r : ℤ) * n)) * ‖PowerSeries.coeff n F‖ ≤ B
  have hp := zero_lt_one.trans (one_lt_prime (p := p))
  rw [zpow_neg, ← Int.natCast_mul, zpow_natCast, pow_mul,
    inv_mul_le_iff₀ (pow_pos (pow_pos hp _) _)]
  calc
    ‖PowerSeries.coeff n F‖ ≤ B ^ (n + 1) := hbound n
    _ = B ^ n * B := pow_succ _ _
    _ ≤ ((p : ℝ) ^ r) ^ n * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr.le _) (by positivity)

end OMA.Mo301487

theorem OMA.solution : type_of% @OMA.S_mo_301487.main := by
  intro p hp F hF
  exact OMA.Mo301487.bounded_of_convergent (OMA.Mo301487.integral_convergent F hF)
