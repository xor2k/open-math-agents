import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1
import Mathlib

/-!
The pointwise Gamma factor at the nonpositive integers forces zeros of the
Mellin transform, which reflect to zeros of the elliptic Dirichlet series.
-/

open Filter MeasureTheory Set
open scoped Topology

private def counterexampleCurve : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -1, 0⟩

private theorem counterexampleCurve_discriminant : counterexampleCurve.Δ = 64 := by
  norm_num [counterexampleCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private theorem mellin_reflection {f : ℝ → ℝ} {ε : ℝ}
    (hinv : ∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) (s : ℂ) :
    mellin (fun t : ℝ ↦ (f t : ℂ)) (-s) =
      (ε : ℂ) * mellin (fun t : ℝ ↦ (f t : ℂ)) (s + 2) := by
  let g : ℝ → ℂ := fun t ↦ f t
  change mellin g (-s) = (ε : ℂ) * mellin g (s + 2)
  calc
    mellin g (-s) = mellin (fun t ↦ g t⁻¹) s := (mellin_comp_inv g s).symm
    _ = mellin (fun t ↦ (ε : ℂ) • ((t : ℂ) ^ (2 : ℂ) • g t)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      congr 1
      dsimp [g]
      rw [← one_div, hinv t ht]
      push_cast
      simp [mul_assoc]
    _ = (ε : ℂ) * mellin g (s + 2) := by
      rw [mellin_const_smul, mellin_cpow_smul, smul_eq_mul]

section DirichletSeries

open Polynomial NumberField IsDedekindDomain WeierstrassCurve ArithmeticFunction
open scoped BigOperators

-- adapted from `fibre_card` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma fibre_card {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) (x : F) :
    Nat.card {y : F // W.toAffine.Equation x y} ≤ 2 := by
  classical
  let P : F[X] := X ^ 2 + C (W.a₁*x+W.a₃) * X - C (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)
  have hL : (X^2 + C (W.a₁*x+W.a₃)*X : F[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le |>.trans_lt (by decide)
  have hP : P.natDegree = 2 := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt, hL]
    rw [hL, natDegree_C]
    decide
  have hPN : P ≠ 0 := fun h ↦ by simp [h] at hP
  let e : {y : F // W.toAffine.Equation x y} ↪ (P.rootSet F) := ⟨fun y ↦ ⟨y, by
    rw [mem_rootSet_of_ne hPN, aeval_def, Algebra.algebraMap_self, eval₂_id]
    have hy := (Affine.equation_iff (W := W.toAffine) x y).mp y.property
    simp only [P, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination hy⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : P.rootSet F ↦ (z : F)) h)⟩
  exact (Nat.card_le_card_of_injective e e.injective).trans (by simpa [hP] using P.ncard_rootSet_le F)

-- adapted from `trace_abs_le` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma trace_abs_le {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    |(Nat.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)| ≤ (Nat.card F : ℝ) := by
  classical
  let e : {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.toAffine.Equation x y} :=
    ⟨fun xy ↦ ⟨xy.1.1, ⟨xy.1.2, xy.property⟩⟩, fun xy ↦ ⟨(xy.1,xy.2.1),xy.2.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : Fintype F := Fintype.ofFinite F
  have hcard : Nat.card W.toAffine.Point = (∑ x : F, Nat.card {y : F // W.toAffine.Equation x y}) + 1 := by
    rw [Nat.card_congr (W.toAffine.pointEquiv.trans e.optionCongr), Finite.card_option]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ fibre_card W x)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h
  rw [hcard, Nat.cast_add, Nat.cast_one]
  have h' : (↑(∑ x : F, Nat.card {y : F // W.toAffine.Equation x y}) : ℝ) ≤ (Nat.card F : ℝ) * 2 := by exact_mod_cast h
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ (↑(∑ x : F, Nat.card {y : F // W.toAffine.Equation x y}) : ℝ) by positivity]

-- adapted from `norm_eq_prime` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma norm_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v
  let : Fact (p : ℕ).Prime := ⟨p.property⟩
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (p : ℕ) :=
    (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans PadicInt.residueField
  exact (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])

-- adapted from `local_quadratic` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma local_quadratic (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v
    ∃ a b : ℤ, |(a : ℝ)| ≤ ((p : ℕ) : ℝ) ∧ |(b : ℝ)| ≤ ((p : ℕ) : ℝ) ∧
      (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 - C a * X + C b * X^2 := by
  classical
  intro p
  let R := v.adicCompletionIntegers ℚ
  let E := W.baseChange (v.adicCompletion ℚ)
  have hp : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
  have hq : Nat.card (IsLocalRing.ResidueField R) = (p : ℕ) := norm_eq_prime v
  have hzero : |((0 : ℤ) : ℝ)| ≤ ((p : ℕ) : ℝ) := by
    rw [Int.cast_zero, abs_zero]
    exact le_trans (by norm_num) hp
  change ∃ a b : ℤ, |(a : ℝ)| ≤ ((p : ℕ) : ℝ) ∧ |(b : ℝ)| ≤ ((p : ℕ) : ℝ) ∧
    E.localPolynomial R = 1 - C a * X + C b * X^2
  rw [localPolynomial]
  split_ifs with hgood hsplit hmult
  · let W₀ := (E.minimal R).reduction R
    let : W₀.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    let : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hq]; exact p.property.ne_zero)
    refine ⟨((p : ℕ) : ℤ) + 1 - Nat.card W₀.toAffine.Point, (p : ℕ), ?_, ?_, ?_⟩
    · have h := trace_abs_le W₀
      simpa [hq] using h
    · simp
    · simp [W₀, hq]
  · refine ⟨1, 0, ?_, hzero, by simp⟩
    simpa only [Int.cast_one, abs_one] using (le_trans (by norm_num : (1 : ℝ) ≤ 2) hp)
  · refine ⟨-1, 0, ?_, hzero, by simp [sub_neg_eq_add]⟩
    simpa only [Int.cast_neg, Int.cast_one, abs_neg, abs_one] using (le_trans (by norm_num : (1 : ℝ) ≤ 2) hp)
  · exact ⟨0, 0, hzero, hzero, by simp⟩

-- adapted from `inverse_quadratic_recurrence` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma inverse_quadratic_recurrence {R : Type*} [CommRing R] (a b : R) :
    let P : PowerSeries R := 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X^2
    let F := PowerSeries.invOfUnit P 1
    F.coeff 0 = 1 ∧ F.coeff 1 = a ∧
      ∀ k : ℕ, F.coeff (k+2) = a * F.coeff (k+1) - b * F.coeff k := by
  intro P F
  have hP : P.constantCoeff = 1 := by simp [P]
  have hF : F.coeff 0 = 1 := by simp [F, PowerSeries.coeff_zero_eq_constantCoeff]
  have hmul := PowerSeries.mul_invOfUnit P (1 : Rˣ) (by simpa using hP)
  change P * F = 1 at hmul
  have he : P * F = F - PowerSeries.X * (PowerSeries.C a * F) +
      PowerSeries.X * (PowerSeries.X * (PowerSeries.C b * F)) := by dsimp [P]; ring
  rw [he] at hmul
  refine ⟨hF, ?_, fun k ↦ ?_⟩
  · have h := congrArg (fun G : PowerSeries R ↦ G.coeff 1) hmul
    simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, add_zero, hF, mul_one, PowerSeries.coeff_one,
      Nat.one_ne_zero, if_false] at h
    exact sub_eq_zero.mp h
  · have h := congrArg (fun G : PowerSeries R ↦ G.coeff (k+2)) hmul
    simp only [map_add, map_sub, PowerSeries.coeff_one, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, if_false, show k + 2 = (k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul] at h
    linear_combination h

-- adapted from `inverse_quadratic_bound` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma inverse_quadratic_bound (p : ℕ) (a b : ℤ)
    (ha : |(a : ℝ)| ≤ (p : ℝ)) (hb : |(b : ℝ)| ≤ (p : ℝ)) (k : ℕ) :
    |((((PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C b * PowerSeries.X ^ 2) 1).coeff k) : ℤ) : ℝ)| ≤ ((p : ℝ)+1)^k := by
  let A := fun k ↦ (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C b * PowerSeries.X ^ 2) 1).coeff k
  let C₀ : ℝ := (p : ℝ)+1
  change |(A k : ℝ)| ≤ C₀^k
  obtain ⟨h₀,h₁,hrec⟩ := inverse_quadratic_recurrence a b
  change A 0 = 1 at h₀
  change A 1 = a at h₁
  change ∀ n : ℕ, A (n+2) = a * A (n+1) - b * A n at hrec
  have hc : 0 ≤ C₀ := by positivity
  have hB : (p:ℝ)*C₀ + p ≤ C₀^2 := by dsimp [C₀]; nlinarith
  induction k using Nat.twoStepInduction with
  | zero => simp [h₀]
  | one => simpa [h₁] using ha.trans (show (p:ℝ) ≤ C₀ by dsimp [C₀]; linarith)
  | more k ih ih' =>
    rw [hrec]
    push_cast
    calc
      _ ≤ |(a:ℝ) * (A (k+1):ℝ)| + |(b:ℝ) * (A k:ℝ)| := abs_sub _ _
      _ ≤ (p:ℝ)*C₀^(k+1) + (p:ℝ)*C₀^k := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul ha ih' (abs_nonneg _) (by positivity))
          (mul_le_mul hb ih (abs_nonneg _) (by positivity))
      _ = ((p:ℝ)*C₀ + p) * C₀^k := by rw [pow_succ _ k]; ring
      _ ≤ C₀^2 * C₀^k := mul_le_mul_of_nonneg_right hB (pow_nonneg hc _)
      _ = _ := by rw [← pow_add, Nat.add_comm]

-- adapted from `mul_prime_power` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma mul_prime_power {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction ℤ)
    (hf : ∀ j : ℕ, f (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) (k : ℕ) :
    (f*g) (p^k) = g (p^k) := by
  conv_rhs => rw [← one_mul g]
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro d hd
  have h : d.1 * d.2 = p^k := (Nat.mem_divisorsAntidiagonal.mp hd).1
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp ⟨d.2, h.symm⟩
  rw [hj, hf]

-- adapted from `other_factor` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma other_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hneq : q ≠ p)
    (F : PowerSeries ℤ) (h0 : F.constantCoeff = 1) (k : ℕ) :
    ofPowerSeries q F (p^k) = (1 : ArithmeticFunction ℤ) (p^k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [h0]
  have hneqone : p^k ≠ 1 := (one_lt_pow' hp.one_lt hk.ne').ne'
  rw [one_apply_ne hneqone, ofPowerSeries_apply hq.one_lt]
  apply Function.extend_apply'
  rintro ⟨j, hj⟩
  have hj0 : j ≠ 0 := by rintro rfl; exact hneqone (by simpa using hj.symm)
  have hd : q ∣ p^k := hj ▸ (dvd_pow_self q hj0)
  exact hneq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))

-- adapted from `euler_prime_power` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma euler_prime_power {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq : ∀ i, (q i).Prime) (hqinj : Function.Injective q)
    (F : ι → PowerSeries ℤ) (h0 : ∀ i, (F i).constantCoeff = 1)
    (i : ι) (k : ℕ) : eulerProduct (fun j ↦ ofPowerSeries (q j) (F j)) ((q i)^k) = (F i).coeff k := by
  classical
  let f := fun j ↦ ofPowerSeries (q j) (F j)
  have hS : ∀ (S : Finset ι) (m : ℕ), (∏ j ∈ S, f j) (q i ^ m) =
      if i ∈ S then f i (q i ^ m) else (1 : ArithmeticFunction ℤ) (q i ^ m) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      intro m
      rw [Finset.prod_insert hj]
      by_cases he : j = i
      · subst j
        rw [mul_comm, mul_prime_power (hq i) _ _ (fun r ↦ by simpa only [if_neg hj] using ih r)]
        simp
      · rw [mul_prime_power (hq i) _ _ (fun r ↦ other_factor (hq i) (hq j) (hqinj.ne he) _ (h0 j) r)]
        rw [ih]
        simp [Ne.symm he]
  obtain ⟨S, hS₁, hS₂⟩ := ((tendsTo_eulerProduct_ofPowerSeries q F h0 ((q i)^k)).and
      (eventually_ge_atTop ({i} : Finset ι))).exists
  have hi : i ∈ S := hS₂ (Finset.mem_singleton_self i)
  rw [← hS₁, hS, if_pos hi]
  exact ofPowerSeries_apply_pow (hq i).one_lt _ _

-- adapted from `multiplicative` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma multiplicative (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  unfold LFunction
  refine isMultiplicative_eulerProduct _ (fun v ↦ ?_)
  unfold localEulerFactor
  apply isMultiplicative_ofPowerSeries_of_isPrimePow
  · rw [norm_eq_prime v]
    exact ⟨Rat.HeightOneSpectrum.primesEquiv v, 1,
      Nat.prime_iff.mp (Rat.HeightOneSpectrum.primesEquiv v).property, Nat.one_pos, pow_one _⟩
  · simp [localPowerSeries]

-- adapted from `eval_prime_power` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma eval_prime_power (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    W.LFunction ((Rat.HeightOneSpectrum.primesEquiv v : ℕ)^k) =
      ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)).coeff k := by
  let q := fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  have hq (v : HeightOneSpectrum (𝓞 ℚ)) : (q v).Prime := by
    change (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime
    rw [norm_eq_prime v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).property
  have hInj : Function.Injective q := by
    intro v w h
    apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    apply Subtype.ext
    exact (norm_eq_prime v).symm.trans (h.trans (norm_eq_prime w))
  let : Northcott q := ⟨fun n ↦ (Set.finite_Iic n).preimage hInj.injOn⟩
  rw [← norm_eq_prime v]
  exact euler_prime_power q hq hInj
    (fun w ↦ (W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun w ↦ by simp [localPowerSeries]) v k

-- adapted from `prime_power_bound` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma prime_power_bound (W : WeierstrassCurve ℚ) {q : ℕ} (hq : q.Prime) (k : ℕ) :
    |(W.LFunction (q^k) : ℝ)| ≤ ((q : ℝ)+1)^k := by
  obtain ⟨v,hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨q,hq⟩
  have hqv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = q := congrArg Subtype.val hv
  rw [← hqv, eval_prime_power]
  obtain ⟨a,b,ha,hb,hP⟩ := local_quadratic W v
  simp only [localPowerSeries, hP, Polynomial.coe_one, Polynomial.coe_sub, Polynomial.coe_add,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  exact inverse_quadratic_bound _ a b ha hb k

-- adapted from `base_bound` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma base_bound (x : ℝ) (hx : 2 ≤ x) : x+1 ≤ x^(7/4 : ℝ) := by
  have hx₀ : 0 ≤ x := by linarith
  have hscale : (3/2 : ℝ) ≤ x^(3/4 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 3/2) (Real.rpow_nonneg hx₀ _) (by decide : (4:ℕ) ≠ 0)).mp
    calc
      (3/2 : ℝ)^4 ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ x^3 := pow_le_pow_left₀ (by norm_num) hx _
      _ = (x^(3/4 : ℝ))^4 := by
        rw [← Real.rpow_mul_natCast hx₀]
        have h : (3/4 : ℝ)*(↑(4:ℕ):ℝ) = (↑(3:ℕ):ℝ) := by norm_num
        rw [h, Real.rpow_natCast]
  calc
    x+1 ≤ x*(3/2) := by linarith
    _ ≤ x*x^(3/4:ℝ) := mul_le_mul_of_nonneg_left hscale hx₀
    _ = x^(7/4:ℝ) := by
      calc x*x^(3/4:ℝ) = x^(1:ℝ) * x^(3/4:ℝ) := by rw [Real.rpow_one]
        _ = x^(7/4:ℝ) := by
          rw [← Real.rpow_add (by linarith : 0 < x)]
          norm_num

-- adapted from `global_bound` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma global_bound (W : WeierstrassCurve ℚ) (n : ℕ) (hn : n ≠ 0) :
    |(W.LFunction n : ℝ)| ≤ (n : ℝ)^(7/4 : ℝ) := by
  have hpair : ((n.primeFactors : Finset ℕ) : Set ℕ).Pairwise
      (fun i j => (i^n.factorization i).Coprime (j^n.factorization j)) := by
    intro i hi j hj hij
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj)).mpr hij).pow _ _
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hn]
  rw [(multiplicative W).map_prod _ _ hpair, Int.cast_prod, Finset.abs_prod]
  calc
    _ ≤ ∏ q ∈ n.primeFactors, (((q : ℝ)^(n.factorization q))^(7/4 : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _)
      intro q hq
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hp := prime_power_bound W hpr (n.factorization q)
      have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (q:ℝ)+1)
        (base_bound (q:ℝ) (by exact_mod_cast hpr.two_le)) (n.factorization q)
      rw [← Real.rpow_mul_natCast (by positivity), mul_comm, Real.rpow_natCast_mul (by positivity)] at hh
      exact hp.trans hh
    _ = _ := by
      rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
      have he : (∏ q ∈ n.primeFactors, (q : ℝ)^(n.factorization q)) = (n : ℝ) := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
      rw [he]

/-- Absolute summability at 3 uses only prime-power recurrences and a vertical-fibre bound. -/
-- adapted from `summable_at_three` in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.lean
private lemma summable_at_three (E : WeierstrassCurve ℚ) :
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3 := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := (11/4 : ℝ)) (by norm_num)
  refine ⟨1, fun n hn ↦ ?_⟩
  simpa only [one_mul, show (11/4 : ℝ)-1 = 7/4 by norm_num, Complex.norm_intCast] using global_bound E n hn

private theorem counterexampleCurve_lseries_limit :
    Tendsto (fun x : ℝ ↦ counterexampleCurve.LSeries (x : ℂ)) atTop (𝓝 1) := by
  let a : ℕ → ℂ := fun n ↦ (counterexampleCurve.LFunction n : ℂ)
  have hsum : LSeriesSummable a 3 := summable_at_three counterexampleCurve
  have habs : LSeries.abscissaOfAbsConv a < ⊤ :=
    hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have h1 : a 1 = 1 := by
    change (counterexampleCurve.LFunction 1 : ℂ) = 1
    rw [(multiplicative counterexampleCurve).map_one, Int.cast_one]
  change Tendsto (fun x : ℝ ↦ LSeries a (x : ℂ)) atTop (𝓝 1)
  simpa only [h1] using LSeries.tendsto_atTop habs

end DirichletSeries

theorem OMA.disproof : ¬ (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1.H2) := by
  intro h
  let : counterexampleCurve.IsElliptic := ⟨by rw [counterexampleCurve_discriminant]; norm_num⟩
  obtain ⟨N, L, f, ε, _, hε, _, hL, _, hinv, _, hM⟩ := h counterexampleCurve
  have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with hε | hε <;> simp [hε]
  have hzero (n : ℕ) : counterexampleCurve.LSeries ((n : ℂ) + 2) = 0 := by
    have hneg : mellin (fun t : ℝ ↦ (f t : ℂ)) (-(n : ℂ)) = 0 := by
      rw [hM]
      simp [Complex.Gammaℂ, Complex.Gamma_neg_nat_eq_zero]
    rw [mellin_reflection hinv, hM] at hneg
    have hΓ : Complex.Gammaℂ ((n : ℂ) + 2) ≠ 0 := by
      rw [show (n : ℂ) + 2 = (↑(n + 1) : ℂ) + 1 by push_cast; ring,
        Complex.Gammaℂ, Complex.Gamma_nat_eq_factorial]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
        (by exact_mod_cast Nat.factorial_ne_zero (n + 1))
    have hpos : 3 / 2 < ((n : ℂ) + 2).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      norm_num
      linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    rw [hL _ hpos] at hneg
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hneg).resolve_left hε0)).resolve_left
      (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hΓ (by norm_num)))
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim := counterexampleCurve_lseries_limit.comp ht
  have heq : (fun n : ℕ ↦ counterexampleCurve.LSeries (((n : ℝ) + 2 : ℝ) : ℂ)) =
      fun _ ↦ 0 := by
    funext n
    simpa using hzero n
  have hlim' : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, heq] using hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim')
