import OMAStatements.S_mo_414229
import Mathlib.Algebra.Ring.GeomSum

namespace OMA.S_mo_414229.Helpers

private lemma part1a {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {V : Type*} (φ : V → K) (v : V) (y : K) (hy : y ≠ 0) (hφ : φ v = y ^ 2) :
    ∃ p1 p2 : {p : K × V // p.1 ^ 2 = φ p.2},
      p1.1.2 = v ∧ p2.1.2 = v ∧ p1 ≠ p2 := by
  refine ⟨⟨(y, v), ?_⟩, ⟨(-y, v), ?_⟩, rfl, rfl, ?_⟩
  · simp [hφ]
  · simp [hφ]
  · intro h
    have hy_eq : y = -y := congrArg (fun p => p.1.1) h
    apply hy
    have h2y : (2 : K) * y = 0 := by
      calc (2 : K) * y = y + y := by ring
        _ = y + (-y) := by nth_rw 2 [hy_eq]
        _ = 0 := add_neg_cancel y
    exact (mul_eq_zero.mp h2y).resolve_left h2

private lemma part1b {K : Type*} [Field K] (P Q : Polynomial K) (hQ : Q ≠ 0) :
    P ^ 2 ≠ Polynomial.X * Q ^ 2 := by
  intro h
  by_cases hP : P = 0
  · subst hP
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    have hXQ : Polynomial.X * Q ^ 2 ≠ 0 :=
      mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hQ)
    exact hXQ h.symm
  · have hdeg := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hQ),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
    omega

private lemma part2a {R : Type*} [CommRing R] (P : Polynomial R) (x y : R) :
    P.eval x - P.eval y = (x - y) * diffQuot P x y ∧
      diffQuot P y y = (Polynomial.derivative P).eval y := by
  constructor
  · rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
    simp only [Polynomial.sum, diffQuot, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← Finset.mul_sum, ← Finset.mul_sum, ← geom_sum₂_mul x y k]
    ring
  · rw [diffQuot, Polynomial.derivative_apply, Polynomial.eval_sum]
    simp only [Polynomial.sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]
    congr 1
    cases k with
    | zero => simp
    | succ n =>
      have hterm : ∀ j ∈ Finset.range (n + 1), y ^ j * y ^ (n - j) = y ^ n := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma part2b {R : Type*} [CommRing R] [IsDomain R] (P : Polynomial R) (x y : R)
    (hder : (Polynomial.derivative P).eval y ≠ 0) :
    (P.eval x = P.eval y ↔ x = y ∨ diffQuot P x y = 0) ∧
      ¬ (x = y ∧ diffQuot P x y = 0) := by
  have ⟨h1, h2⟩ := part2a P x y
  constructor
  · rw [← sub_eq_zero, h1, mul_eq_zero, sub_eq_zero]
  · rintro ⟨rfl, hdq⟩
    exact hder (h2.symm.trans hdq)

private lemma part3a {R : Type*} [CommRing R] (P Q : Polynomial R) (a b : R) :
    evalDual (P + Q) a b = dualAdd (evalDual P a b) (evalDual Q a b) ∧
      evalDual (P * Q) a b = dualMul (evalDual P a b) (evalDual Q a b) := by
  constructor
  · simp only [evalDual, dualAdd, Polynomial.eval_add, Polynomial.derivative_add]
    ext <;> simp <;> ring
  · simp only [evalDual, dualMul, Polynomial.eval_mul, Polynomial.derivative_mul]
    ext <;> simp <;> ring

private lemma part3b {K : Type*} [Field K] (P : Polynomial K) (a w : K)
    (hder : (Polynomial.derivative P).eval a ≠ 0) :
    ∃! b : K, evalDual P a b = (P.eval a, w) := by
  refine ⟨w / (Polynomial.derivative P).eval a, ?_, ?_⟩
  · simp only [evalDual, Prod.mk.injEq, true_and]
    exact mul_div_cancel₀ w hder
  · intro b hb
    simp only [evalDual, Prod.mk.injEq, true_and] at hb
    rw [eq_div_iff hder, mul_comm]
    exact hb

private lemma part4a {R : Type*} [CommRing R] (P : Polynomial R) (a h : R) :
    ∃ r : R, P.eval (a + h) = P.eval a + (Polynomial.derivative P).eval a * h + h ^ 2 * r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨rp, hrp⟩
    rcases hq with ⟨rq, hrq⟩
    refine ⟨rp + rq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hrp, hrq]
    ring
  | monomial n c =>
    have hpow : ∀ k : ℕ, ∃ r : R,
        (a + h) ^ k = a ^ k + (k : R) * a ^ (k - 1) * h + h ^ 2 * r := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        rcases ih with ⟨rk, hrk⟩
        cases k with
        | zero => exact ⟨0, by simp⟩
        | succ m =>
          refine ⟨(m + 1 : R) * a ^ m + (a + h) * rk, ?_⟩
          rw [pow_succ', hrk]
          push_cast
          ring
    rcases hpow n with ⟨r, hr⟩
    refine ⟨c * r, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, hr]
    ring

private lemma part4b {R : Type*} [CommRing R] (P : Polynomial R) (a u m : R)
    (hmP : m ∣ P.eval a) (hmD : m ∣ (1 - (Polynomial.derivative P).eval a * u)) :
    let a1 := newtonStep P a u
    let u1 := newtonInvStep P a1 u
    m ∣ (a1 - a) ∧ m ^ 2 ∣ P.eval a1 ∧ m ^ 2 ∣ (1 - (Polynomial.derivative P).eval a1 * u1) := by
  intro a1 u1
  have ha1 : a1 - a = -u * P.eval a := by
    simp only [a1, newtonStep]
    ring
  have hma : m ∣ (a1 - a) := by
    rw [ha1]
    exact dvd_mul_of_dvd_right hmP (-u)
  refine ⟨hma, ?_, ?_⟩
  · have hsum : a1 = a + (-u * P.eval a) := by
      simp only [a1, newtonStep]
      ring
    rcases part4a P a (-u * P.eval a) with ⟨r, hr⟩
    rw [hsum, hr]
    have halg : P.eval a + (Polynomial.derivative P).eval a * (-u * P.eval a) +
        (-u * P.eval a) ^ 2 * r =
        P.eval a * (1 - (Polynomial.derivative P).eval a * u) +
        P.eval a ^ 2 * (u ^ 2 * r) := by ring
    rw [halg]
    exact dvd_add (by rw [sq]; exact mul_dvd_mul hmP hmD)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hmP 2) _)
  · have hder_diff : m ∣ ((Polynomial.derivative P).eval a1 - (Polynomial.derivative P).eval a) := by
      rw [(part2a (Polynomial.derivative P) a1 a).1]
      exact dvd_mul_of_dvd_left hma _
    have hm_inv1 : m ∣ (1 - (Polynomial.derivative P).eval a1 * u) := by
      have halg : 1 - (Polynomial.derivative P).eval a1 * u =
          (1 - (Polynomial.derivative P).eval a * u) -
          ((Polynomial.derivative P).eval a1 - (Polynomial.derivative P).eval a) * u := by ring
      rw [halg]
      exact dvd_sub hmD (dvd_mul_of_dvd_left hder_diff u)
    have hsq : 1 - (Polynomial.derivative P).eval a1 * u1 =
        (1 - (Polynomial.derivative P).eval a1 * u) ^ 2 := by
      simp only [u1, newtonInvStep]
      ring
    rw [hsq]
    exact pow_dvd_pow_of_dvd hm_inv1 2

end OMA.S_mo_414229.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_414229.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro K _ h2 V φ v y hy hφ
    exact OMA.S_mo_414229.Helpers.part1a h2 φ v y hy hφ
  · exact fun P Q hQ => OMA.S_mo_414229.Helpers.part1b P Q hQ
  · exact fun P x y => OMA.S_mo_414229.Helpers.part2a P x y
  · exact fun P x y hder => OMA.S_mo_414229.Helpers.part2b P x y hder
  · exact fun P Q a b => OMA.S_mo_414229.Helpers.part3a P Q a b
  · exact fun P a w hder => OMA.S_mo_414229.Helpers.part3b P a w hder
  · exact fun P a h => OMA.S_mo_414229.Helpers.part4a P a h
  · exact fun P a u m hmP hmD => OMA.S_mo_414229.Helpers.part4b P a u m hmP hmD
