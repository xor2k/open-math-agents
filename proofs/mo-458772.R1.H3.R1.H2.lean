import OMAReductions.R_mo_458772_R1_H3_R1
import Mathlib

-- Credit: @longvvy

/-! Proof of `mo-458772.R1.H3.R1.H2`: a finite group of `ℂ`-automorphisms of a Weyl division
algebra stabilizing a Weyl rational subfield `ℂ(t)` fixes a Weyl division subalgebra `E ⊆ D^G`
over which `D` is right-spanned by at most `|G|` elements. -/

namespace OMA_mo_458772_R1_H3_R1_H2

open Polynomial

/- ### Section 1: Weyl commutators, rational subfield `ℂ(x)`, and division-ring elimination -/

private lemma comm_d_pow_x {D : Type*} [Ring D] {x d : D} (hdx : d * x - x * d = 1) :
    ∀ n : ℕ, d * x ^ (n + 1) - x ^ (n + 1) * d = ((n + 1 : ℕ) : D) * x ^ n
  | 0 => by simpa using hdx
  | n + 1 => by
    have ih := comm_d_pow_x hdx n
    have hsplit : d * x ^ (n + 2) - x ^ (n + 2) * d =
        (d * x - x * d) * x ^ (n + 1) + x * (d * x ^ (n + 1) - x ^ (n + 1) * d) := by
      simp only [pow_succ', mul_sub, sub_mul, mul_assoc]; abel
    rw [hsplit, hdx, one_mul, ih]
    have hcomm : x * (((n + 1 : ℕ) : D) * x ^ n) = ((n + 1 : ℕ) : D) * x ^ (n + 1) := by
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, ← pow_succ']
    rw [hcomm]; push_cast; simp only [add_mul, one_mul]; abel

private lemma comm_pow_d_x {D : Type*} [Ring D] {x d : D} (hdx : d * x - x * d = 1) :
    ∀ n : ℕ, d ^ (n + 1) * x - x * d ^ (n + 1) = ((n + 1 : ℕ) : D) * d ^ n
  | 0 => by simpa using hdx
  | n + 1 => by
    have ih := comm_pow_d_x hdx n
    have hsplit : d ^ (n + 2) * x - x * d ^ (n + 2) =
        d * (d ^ (n + 1) * x - x * d ^ (n + 1)) + (d * x - x * d) * d ^ (n + 1) := by
      simp only [pow_succ', mul_sub, sub_mul, mul_assoc]; abel
    rw [hsplit, hdx, one_mul, ih]
    have hcomm : d * (((n + 1 : ℕ) : D) * d ^ n) = ((n + 1 : ℕ) : D) * d ^ (n + 1) := by
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, ← pow_succ']
    rw [hcomm]; push_cast; simp only [add_mul, one_mul]

private lemma comm_d_aeval {D : Type*} [Ring D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) (p : Polynomial ℂ) :
    d * Polynomial.aeval x p - Polynomial.aeval x p * d = Polynomial.aeval x p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul]; rw [← ihp, ← ihq]; abel
  | monomial n a =>
    cases n with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C, Polynomial.derivative_C, map_zero]
      rw [Algebra.commutes, sub_self]
    | succ n =>
      rw [Polynomial.derivative_monomial]
      simp only [Polynomial.aeval_monomial, Nat.add_sub_cancel]
      have hcomm : d * algebraMap ℂ D a = algebraMap ℂ D a * d := (Algebra.commutes a d).symm
      calc d * (algebraMap ℂ D a * x ^ (n + 1)) - algebraMap ℂ D a * x ^ (n + 1) * d
          = algebraMap ℂ D a * (d * x ^ (n + 1) - x ^ (n + 1) * d) := by
              rw [mul_sub, ← mul_assoc, hcomm, mul_assoc, mul_assoc]
        _ = algebraMap ℂ D a * (((n + 1 : ℕ) : D) * x ^ n) := by rw [comm_d_pow_x hdx n]
        _ = algebraMap ℂ D (a * ((n + 1 : ℕ) : ℂ)) * x ^ n := by rw [map_mul, map_natCast, mul_assoc]

private lemma derivative_ne_zero_of_natDegree_pos {p : Polynomial ℂ} (hdeg : 0 < p.natDegree) :
    p.derivative ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (p.natDegree - 1)) h0
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hdeg] at hcoeff
  have hsub : ((p.natDegree - 1 : ℕ) : ℂ) + 1 = (p.natDegree : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel hdeg
  rw [hsub] at hcoeff
  have hne_lead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hp0; rw [hp0, Polynomial.natDegree_zero] at hdeg; omega)
  have hne_nat : ((p.natDegree : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hne_lead hne_nat hcoeff

private lemma aeval_ne_zero_of_ne_zero {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) (p : Polynomial ℂ) (hp : p ≠ 0) :
    Polynomial.aeval x p ≠ 0 := by
  suffices ∀ (k : ℕ) (p : Polynomial ℂ), p.natDegree ≤ k → p ≠ 0 → Polynomial.aeval x p ≠ 0 from
    this p.natDegree p le_rfl hp
  intro k
  induction k with
  | zero =>
    intro p hdeg hp h0
    have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : p.coeff 0 ≠ 0 := fun hc => hp (by rw [hpC, hc, map_zero])
    rw [hpC, Polynomial.aeval_C] at h0
    exact hc0 ((algebraMap ℂ D).injective (by simpa using h0))
  | succ k ih =>
    intro p hdeg hp h0
    by_cases hpos : 0 < p.natDegree
    · have hderiv_ne : p.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos hpos
      have hderiv_deg : p.derivative.natDegree ≤ k := by
        have := Polynomial.natDegree_derivative_lt (by omega : p.natDegree ≠ 0); omega
      have hderiv_zero : Polynomial.aeval x p.derivative = 0 := by
        rw [← comm_d_aeval hdx p, h0, mul_zero, zero_mul, sub_self]
      exact ih p.derivative hderiv_deg hderiv_ne hderiv_zero
    · exact ih p (by omega) hp h0

private lemma aeval_injective {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) : Function.Injective (Polynomial.aeval x : Polynomial ℂ → D) := by
  intro p q hpq
  by_contra hne
  exact aeval_ne_zero_of_ne_zero hdx (p - q) (sub_ne_zero.mpr hne) (by rw [map_sub, hpq, sub_self])

private def ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) : Set D :=
  {z | ∃ p q : Polynomial ℂ, Polynomial.aeval x q ≠ 0 ∧
    z = Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹}

private lemma aeval_comm {D : Type*} [Ring D] [Algebra ℂ D] (x : D) (p q : Polynomial ℂ) :
    Polynomial.aeval x p * Polynomial.aeval x q = Polynomial.aeval x q * Polynomial.aeval x p := by
  rw [← map_mul, mul_comm, map_mul]

private lemma aeval_comm_inv {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D)
    (p q : Polynomial ℂ) :
    Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹ =
      (Polynomial.aeval x q)⁻¹ * Polynomial.aeval x p := by
  by_cases hq : Polynomial.aeval x q = 0
  · simp [hq]
  · calc Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹
        = (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x q * Polynomial.aeval x p) *
            (Polynomial.aeval x q)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      _ = (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x p * Polynomial.aeval x q) *
            (Polynomial.aeval x q)⁻¹ := by rw [aeval_comm x q p]
      _ = (Polynomial.aeval x q)⁻¹ * Polynomial.aeval x p := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hq, mul_one]

private lemma ratSet_aeval {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) (p : Polynomial ℂ) :
    Polynomial.aeval x p ∈ ratSet x := ⟨p, 1, by simp, by simp⟩

private lemma ratSet_zero {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) : (0 : D) ∈ ratSet x := by
  simpa using ratSet_aeval x 0

private lemma ratSet_one {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) : (1 : D) ∈ ratSet x := by
  simpa using ratSet_aeval x 1

private lemma ratSet_algebraMap {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) (c : ℂ) :
    algebraMap ℂ D c ∈ ratSet x := by
  simpa using ratSet_aeval x (Polynomial.C c)

private lemma ratSet_x {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) : x ∈ ratSet x := by
  simpa using ratSet_aeval x Polynomial.X

private lemma ratSet_add {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a b : D}
    (ha : a ∈ ratSet x) (hb : b ∈ ratSet x) : a + b ∈ ratSet x := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, mul_inv_rev, add_mul]
  congr 1
  · rw [← mul_assoc, mul_assoc (Polynomial.aeval x p₁), mul_inv_cancel₀ hq₂, mul_one]
  · calc Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹
        = Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹ *
            (Polynomial.aeval x q₁ * (Polynomial.aeval x q₁)⁻¹) := by rw [mul_inv_cancel₀ hq₁, mul_one]
      _ = Polynomial.aeval x p₂ * Polynomial.aeval x q₁ *
            ((Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹) := by
          rw [← mul_assoc, mul_assoc (Polynomial.aeval x p₂),
            ← aeval_comm_inv x q₁ q₂, ← mul_assoc, mul_assoc]

private lemma ratSet_neg {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a : D}
    (ha : a ∈ ratSet x) : -a ∈ ratSet x := by
  obtain ⟨p, q, hq, rfl⟩ := ha; exact ⟨-p, q, hq, by simp⟩

private lemma ratSet_sub {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a b : D}
    (ha : a ∈ ratSet x) (hb : b ∈ ratSet x) : a - b ∈ ratSet x := by
  rw [sub_eq_add_neg]; exact ratSet_add ha (ratSet_neg hb)

private lemma ratSet_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a b : D}
    (ha : a ∈ ratSet x) (hb : b ∈ ratSet x) : a * b ∈ ratSet x := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  rw [map_mul, map_mul, mul_inv_rev]
  calc Polynomial.aeval x p₁ * (Polynomial.aeval x q₁)⁻¹ *
          (Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹)
      = Polynomial.aeval x p₁ * ((Polynomial.aeval x q₁)⁻¹ * Polynomial.aeval x p₂) *
          (Polynomial.aeval x q₂)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval x p₁ * (Polynomial.aeval x p₂ * (Polynomial.aeval x q₁)⁻¹) *
          (Polynomial.aeval x q₂)⁻¹ := by rw [← aeval_comm_inv x p₂ q₁]
    _ = Polynomial.aeval x p₁ * Polynomial.aeval x p₂ *
          ((Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹) := by
          have hinv : (Polynomial.aeval x q₁)⁻¹ * (Polynomial.aeval x q₂)⁻¹ =
              (Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹ := by
            rw [← mul_inv_rev, ← mul_inv_rev, aeval_comm x q₂ q₁]
          rw [mul_assoc, mul_assoc, hinv, ← mul_assoc]

private lemma ratSet_inv {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a : D}
    (ha : a ∈ ratSet x) : a⁻¹ ∈ ratSet x := by
  by_cases ha0 : a = 0
  · rw [ha0, inv_zero]; exact ratSet_zero x
  · obtain ⟨p, q, hq, rfl⟩ := ha
    have hp : Polynomial.aeval x p ≠ 0 := fun hp0 => ha0 (by simp [hp0])
    exact ⟨q, p, hp, by rw [mul_inv_rev, inv_inv]⟩

private lemma ratSet_comm {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a b : D}
    (ha : a ∈ ratSet x) (hb : b ∈ ratSet x) : a * b = b * a := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  have hinv : (Polynomial.aeval x q₁)⁻¹ * (Polynomial.aeval x q₂)⁻¹ =
      (Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev, aeval_comm x q₂ q₁]
  calc Polynomial.aeval x p₁ * (Polynomial.aeval x q₁)⁻¹ *
          (Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹)
      = Polynomial.aeval x p₁ * ((Polynomial.aeval x q₁)⁻¹ * Polynomial.aeval x p₂) *
          (Polynomial.aeval x q₂)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval x p₁ * (Polynomial.aeval x p₂ * (Polynomial.aeval x q₁)⁻¹) *
          (Polynomial.aeval x q₂)⁻¹ := by rw [← aeval_comm_inv x p₂ q₁]
    _ = (Polynomial.aeval x p₁ * Polynomial.aeval x p₂) *
          ((Polynomial.aeval x q₁)⁻¹ * (Polynomial.aeval x q₂)⁻¹) := by simp only [mul_assoc]
    _ = (Polynomial.aeval x p₂ * Polynomial.aeval x p₁) *
          ((Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹) := by rw [aeval_comm x p₁ p₂, hinv]
    _ = Polynomial.aeval x p₂ * (Polynomial.aeval x p₁ * (Polynomial.aeval x q₂)⁻¹) *
          (Polynomial.aeval x q₁)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval x p₂ * ((Polynomial.aeval x q₂)⁻¹ * Polynomial.aeval x p₁) *
          (Polynomial.aeval x q₁)⁻¹ := by rw [aeval_comm_inv x p₁ q₂]
    _ = Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹ *
          (Polynomial.aeval x p₁ * (Polynomial.aeval x q₁)⁻¹) := by simp only [mul_assoc]

private lemma ratSet_pow {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a : D}
    (ha : a ∈ ratSet x) : ∀ n : ℕ, a ^ n ∈ ratSet x
  | 0 => by simpa using ratSet_one x
  | n + 1 => by rw [pow_succ]; exact ratSet_mul (ratSet_pow ha n) ha

private lemma ratSet_sum {D : Type*} [DivisionRing D] [Algebra ℂ D] {x : D} {ι : Type*}
    (s : Finset ι) (f : ι → D) (hf : ∀ i ∈ s, f i ∈ ratSet x) :
    ∑ i ∈ s, f i ∈ ratSet x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ratSet_zero x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ratSet_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ratSet_smul {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a : D}
    (c : ℂ) (ha : a ∈ ratSet x) : c • a ∈ ratSet x := by
  rw [Algebra.smul_def]; exact ratSet_mul (ratSet_algebraMap x c) ha

private lemma ratSet_deriv_eq {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) (p q : Polynomial ℂ) (hq : Polynomial.aeval x q ≠ 0) :
    d * (Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹) -
      Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹ * d =
      Polynomial.aeval x (p.derivative * q - p * q.derivative) *
        (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x q)⁻¹ := by
  have hQinv : d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d =
      -(Polynomial.aeval x q)⁻¹ * Polynomial.aeval x q.derivative * (Polynomial.aeval x q)⁻¹ := by
    have h1 : (d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d) *
        Polynomial.aeval x q = -(Polynomial.aeval x q)⁻¹ * Polynomial.aeval x q.derivative := by
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hq, mul_one, ← comm_d_aeval hdx q,
        neg_mul, mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hq, one_mul, neg_sub]
    calc d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d
        = (d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d) *
            Polynomial.aeval x q * (Polynomial.aeval x q)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hq, mul_one]
      _ = -(Polynomial.aeval x q)⁻¹ * Polynomial.aeval x q.derivative * (Polynomial.aeval x q)⁻¹ := by rw [h1]
  have hsplit : d * (Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹) -
      Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹ * d =
      (d * Polynomial.aeval x p - Polynomial.aeval x p * d) * (Polynomial.aeval x q)⁻¹ +
      Polynomial.aeval x p * (d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d) := by
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  rw [hsplit, comm_d_aeval hdx p, hQinv, map_sub, map_mul, map_mul, sub_mul, sub_mul]
  have h1 : Polynomial.aeval x p.derivative * (Polynomial.aeval x q)⁻¹ =
      Polynomial.aeval x p.derivative * Polynomial.aeval x q *
        (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x q)⁻¹ := by
    rw [mul_assoc (Polynomial.aeval x p.derivative), mul_inv_cancel₀ hq, mul_one]
  have h2 : Polynomial.aeval x p *
      (-(Polynomial.aeval x q)⁻¹ * Polynomial.aeval x q.derivative * (Polynomial.aeval x q)⁻¹) =
      -(Polynomial.aeval x p * Polynomial.aeval x q.derivative *
        (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x q)⁻¹) := by
    rw [neg_mul, neg_mul, mul_neg]
    congr 1
    calc Polynomial.aeval x p * ((Polynomial.aeval x q)⁻¹ * Polynomial.aeval x q.derivative *
            (Polynomial.aeval x q)⁻¹)
        = Polynomial.aeval x p * (Polynomial.aeval x q.derivative * (Polynomial.aeval x q)⁻¹) *
            (Polynomial.aeval x q)⁻¹ := by
          rw [← aeval_comm_inv x q.derivative q]; simp only [mul_assoc]
      _ = Polynomial.aeval x p * Polynomial.aeval x q.derivative *
            (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x q)⁻¹ := by simp only [mul_assoc]
  rw [h1, h2, sub_eq_add_neg]

private lemma ratSet_deriv {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d f : D}
    (hdx : d * x - x * d = 1) (hf : f ∈ ratSet x) : d * f - f * d ∈ ratSet x := by
  obtain ⟨p, q, hq, rfl⟩ := hf
  rw [ratSet_deriv_eq hdx p q hq]
  exact ratSet_mul (ratSet_mul (ratSet_aeval x _) (ratSet_inv (ratSet_aeval x q)))
    (ratSet_inv (ratSet_aeval x q))

private lemma exists_coprime_pair {p q : Polynomial ℂ} (hq : q ≠ 0) :
    ∃ g p₁ q₁ : Polynomial ℂ, g ≠ 0 ∧ q₁ ≠ 0 ∧ p = g * p₁ ∧ q = g * q₁ ∧ IsCoprime p₁ q₁ := by
  let g := EuclideanDomain.gcd p q
  have hg_ne : g ≠ 0 := fun hg0 => hq (by
    have h : g ∣ q := EuclideanDomain.gcd_dvd_right p q
    rw [hg0, zero_dvd_iff] at h
    exact h)
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hq₁_ne : q₁ ≠ 0 := fun h => hq (by rw [hq₁, h, mul_zero])
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    have hmul : g * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁) = g * 1 := by
      calc g * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
          = (g * p₁) * EuclideanDomain.gcdA p q + (g * q₁) * EuclideanDomain.gcdB p q := by ring
        _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  exact ⟨g, p₁, q₁, hg_ne, hq₁_ne, hp₁, hq₁, hcop⟩

private lemma ratSet_deriv_ne_zero {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d f : D}
    (hdx : d * x - x * d = 1) (hf : f ∈ ratSet x) (hnotC : ∀ c : ℂ, f ≠ algebraMap ℂ D c) :
    d * f - f * d ≠ 0 := by
  intro h0
  obtain ⟨p, q, hq, rfl⟩ := hf
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  rw [ratSet_deriv_eq hdx p q hq] at h0
  have hrel : Polynomial.aeval x (p.derivative * q - p * q.derivative) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero hq))).resolve_right
      (inv_ne_zero hq)
  have hpq : p.derivative * q - p * q.derivative = 0 := by
    by_contra hne
    exact aeval_ne_zero_of_ne_zero hdx _ hne hrel
  have hpq_eq : p.derivative * q = p * q.derivative := sub_eq_zero.mp hpq
  obtain ⟨g, p₁, q₁, hg_ne, hq₁_ne, hp₁, hq₁, hcop⟩ := exists_coprime_pair hq0
  have hpq₁ : p₁.derivative * q₁ = p₁ * q₁.derivative := by
    have h1 : (g * p₁).derivative * (g * q₁) = (g * p₁) * (g * q₁).derivative := by
      rw [← hp₁, ← hq₁]; exact hpq_eq
    simp only [Polynomial.derivative_mul] at h1
    have h2 : g * g * (p₁.derivative * q₁) = g * g * (p₁ * q₁.derivative) := by
      linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero hg_ne hg_ne) h2
  have hq₁_dvd : q₁ ∣ q₁.derivative :=
    hcop.symm.dvd_of_dvd_mul_left ⟨p₁.derivative, by rw [← hpq₁, mul_comm]⟩
  have hq₁_deg : q₁.natDegree = 0 := by
    by_contra hpos
    have hd_ne : q₁.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos (Nat.pos_of_ne_zero hpos)
    have hle := Polynomial.natDegree_le_of_dvd hq₁_dvd hd_ne
    have hlt := Polynomial.natDegree_derivative_lt hpos
    omega
  have hp₁_deg : p₁.natDegree = 0 := by
    have hqd0 : q₁.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq₁_deg, Polynomial.derivative_C]
    rw [hqd0, mul_zero] at hpq₁
    have hpd0 : p₁.derivative = 0 := (mul_eq_zero.mp hpq₁).resolve_right hq₁_ne
    by_contra hpos
    exact derivative_ne_zero_of_natDegree_pos (Nat.pos_of_ne_zero hpos) hpd0
  have hp₁C := Polynomial.eq_C_of_natDegree_eq_zero hp₁_deg
  have hq₁C := Polynomial.eq_C_of_natDegree_eq_zero hq₁_deg
  have hg_aeval : Polynomial.aeval x g ≠ 0 := aeval_ne_zero_of_ne_zero hdx g hg_ne
  apply hnotC (p₁.coeff 0 * (q₁.coeff 0)⁻¹)
  rw [hp₁, hq₁, map_mul, map_mul, mul_inv_rev, map_mul, map_inv₀]
  have hp₁_ev : Polynomial.aeval x p₁ = algebraMap ℂ D (p₁.coeff 0) := by
    conv_lhs => rw [hp₁C]
    exact Polynomial.aeval_C _ _
  have hq₁_ev : Polynomial.aeval x q₁ = algebraMap ℂ D (q₁.coeff 0) := by
    conv_lhs => rw [hq₁C]
    exact Polynomial.aeval_C _ _
  rw [hp₁_ev, hq₁_ev]
  calc Polynomial.aeval x g * algebraMap ℂ D (p₁.coeff 0) *
          ((algebraMap ℂ D (q₁.coeff 0))⁻¹ * (Polynomial.aeval x g)⁻¹)
      = algebraMap ℂ D (p₁.coeff 0) * (algebraMap ℂ D (q₁.coeff 0))⁻¹ *
          (Polynomial.aeval x g * (Polynomial.aeval x g)⁻¹) := by
        rw [← Algebra.commutes (p₁.coeff 0), mul_assoc (algebraMap ℂ D (p₁.coeff 0)),
          ← mul_assoc (Polynomial.aeval x g), ← map_inv₀ (algebraMap ℂ D),
          ← Algebra.commutes (q₁.coeff 0)⁻¹]
        simp only [map_inv₀, mul_assoc]
    _ = algebraMap ℂ D (p₁.coeff 0) * (algebraMap ℂ D (q₁.coeff 0))⁻¹ := by
        rw [mul_inv_cancel₀ hg_aeval, mul_one]

private def ratSubalgebra {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) : Subalgebra ℂ D where
  carrier := ratSet x
  mul_mem' ha hb := ratSet_mul ha hb
  one_mem' := ratSet_one x
  add_mem' ha hb := ratSet_add ha hb
  zero_mem' := ratSet_zero x
  algebraMap_mem' c := ratSet_algebraMap x c

/-- The commutative subfield `ℂ(x)` inside `D`. -/
private def RatField {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) : Type _ :=
  ratSubalgebra x

private instance {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) : CommRing (RatField x) :=
  { (inferInstance : Ring (ratSubalgebra x)) with
    mul_comm := fun a b => Subtype.ext (ratSet_comm a.2 b.2) }

private noncomputable instance {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) :
    Field (RatField x) := by
  classical
  exact
    { (inferInstance : CommRing (RatField x)) with
      inv := fun a => ⟨a.1⁻¹, ratSet_inv a.2⟩
      mul_inv_cancel := fun a ha => Subtype.ext (mul_inv_cancel₀ (fun h => ha (Subtype.ext h)))
      inv_zero := Subtype.ext inv_zero
      exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      nnqsmul := _
      qsmul := _ }

private instance {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) : Algebra ℂ (RatField x) :=
  (inferInstance : Algebra ℂ (ratSubalgebra x))

private lemma exists_nonzero_right_solution {E : Type*} [DivisionRing E] {ι : Type*} [DecidableEq ι]
    (s : Finset ℕ) :
    ∀ (t : Finset ι) (f : ℕ → ι → E), s.card < t.card →
      ∃ c : ι → E, (∀ j, j ∉ t → c j = 0) ∧ (∃ j ∈ t, c j ≠ 0) ∧
        ∀ i ∈ s, ∑ j ∈ t, f i j * c j = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro t f ht
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp ht
    refine ⟨fun j => if j = j₀ then 1 else 0, ?_, ⟨j₀, hj₀, by simp⟩, ?_⟩
    · intro j hj; simp [show j ≠ j₀ from fun h => hj (h ▸ hj₀)]
    · intro i hi; simp at hi
  | @insert i₀ s' hi₀ ih =>
    intro t f ht
    rw [Finset.card_insert_of_notMem hi₀] at ht
    by_cases hall : ∀ j ∈ t, f i₀ j = 0
    · obtain ⟨c, hsupp, hnz, hsol⟩ := ih t f (Nat.lt_of_succ_lt ht)
      refine ⟨c, hsupp, hnz, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.sum_eq_zero fun j hj => by simp [hall j hj]
      · exact hsol i hi'
    · push Not at hall
      obtain ⟨j₀, hj₀, hfj₀⟩ := hall
      let t' := t.erase j₀
      have ht'card : s'.card < t'.card := by
        dsimp only [t']
        have := Finset.card_erase_add_one hj₀; omega
      let f' : ℕ → ι → E := fun i j => f i j - f i j₀ * (f i₀ j₀)⁻¹ * f i₀ j
      obtain ⟨b, hb_supp, ⟨j₁, hj₁, hbj₁⟩, hb_sol⟩ := ih t' f' ht'card
      let c₀ : E := -(f i₀ j₀)⁻¹ * ∑ j ∈ t', f i₀ j * b j
      let c : ι → E := fun j => if j = j₀ then c₀ else b j
      have hj₁_ne : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁).1
      have hj₁_mem : j₁ ∈ t := (Finset.mem_erase.mp hj₁).2
      refine ⟨c, ?_, ⟨j₁, hj₁_mem, by simp [c, hj₁_ne, hbj₁]⟩, ?_⟩
      · intro j hj
        have hne : j ≠ j₀ := fun h => hj (h ▸ hj₀)
        have hnt' : j ∉ t' := fun h => hj (Finset.mem_erase.mp h).2
        simp [c, hne, hb_supp j hnt']
      · intro i hi
        have hsplit : ∑ j ∈ t, f i j * c j = f i j₀ * c j₀ + ∑ j ∈ t', f i j * c j := by
          rw [← Finset.add_sum_erase t (fun j => f i j * c j) hj₀]
        have hsum_t' : ∑ j ∈ t', f i j * c j = ∑ j ∈ t', f i j * b j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [c, (Finset.mem_erase.mp hj).1]
        rw [hsplit, hsum_t']
        have hc₀_val : c j₀ = c₀ := by simp [c]
        rw [hc₀_val]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · dsimp only [c₀]
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hfj₀, one_mul, neg_add_cancel]
        · have hbi := hb_sol i hi'
          dsimp only [f'] at hbi
          have hexp : ∑ j ∈ t', (f i j - f i j₀ * (f i₀ j₀)⁻¹ * f i₀ j) * b j =
              (∑ j ∈ t', f i j * b j) -
                f i j₀ * (f i₀ j₀)⁻¹ * ∑ j ∈ t', f i₀ j * b j := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          rw [hexp, sub_eq_zero] at hbi
          dsimp only [c₀]
          rw [hbi, neg_mul, mul_neg, ← mul_assoc, neg_add_cancel]

private lemma inv_mem_of_finite_right_span {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (E : Subalgebra ℂ D) (hEinv : ∀ z ∈ E, z⁻¹ ∈ E)
    {m : ℕ} (g : Fin m → D)
    (M : Set D) (hM_def : M = {z : D | ∃ c : Fin m → D, (∀ i, c i ∈ E) ∧ z = ∑ i : Fin m, g i * c i})
    {b : D} (hb0 : b ≠ 0) (h1M : (1 : D) ∈ M) (hbM : ∀ z ∈ M, b * z ∈ M) :
    b⁻¹ ∈ M := by
  classical
  have hpowM : ∀ k : ℕ, b ^ k ∈ M := by
    intro k
    induction k with
    | zero => simpa using h1M
    | succ k ih => rw [pow_succ']; exact hbM _ ih
  let : DivisionRing E :=
    { (inferInstance : Ring E) with
      inv := fun a => ⟨a.1⁻¹, hEinv a.1 a.2⟩
      mul_inv_cancel := fun a ha => Subtype.ext (mul_inv_cancel₀ (fun h => ha (Subtype.ext h)))
      inv_zero := Subtype.ext inv_zero
      exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      nnqsmul := _
      qsmul := _ }
  have hrep : ∀ j : Fin (m + 1), ∃ A : Fin m → E, b ^ j.val = ∑ i : Fin m, g i * (A i).1 := by
    intro j
    have hmem := hpowM j.val
    rw [hM_def] at hmem
    rcases hmem with ⟨c, hcE, hceq⟩
    exact ⟨fun i => ⟨c i, hcE i⟩, hceq⟩
  choose A hA using hrep
  have hlt : (Finset.range m).card < (Finset.univ : Finset (Fin (m + 1))).card := by simp
  obtain ⟨c, _, ⟨j₁, _, hcj₁⟩, hsol⟩ :=
    exists_nonzero_right_solution (E := E) (Finset.range m) Finset.univ
      (fun i j => if hi : i < m then A j ⟨i, hi⟩ else 0) hlt
  have hsum0 : ∑ j : Fin (m + 1), b ^ j.val * (c j).1 = 0 := by
    calc ∑ j : Fin (m + 1), b ^ j.val * (c j).1
        = ∑ j : Fin (m + 1), (∑ i : Fin m, g i * (A j i).1) * (c j).1 := by
          refine Finset.sum_congr rfl fun j _ => by rw [hA j]
      _ = ∑ j : Fin (m + 1), ∑ i : Fin m, g i * ((A j i).1 * (c j).1) := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; simp_rw [mul_assoc]
      _ = ∑ i : Fin m, g i * (∑ j : Fin (m + 1), (A j i).1 * (c j).1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi := hsol i.val (Finset.mem_range.mpr i.2)
          have hval : (∑ j : Fin (m + 1), (A j i).1 * (c j).1) = 0 := by
            have := congrArg Subtype.val hi
            simpa [i.2] using this
          rw [hval, mul_zero]
  have hex : ∃ k : ℕ, ∃ hk : k < m + 1, c ⟨k, hk⟩ ≠ 0 := ⟨j₁.val, j₁.2, hcj₁⟩
  set j₀ := Nat.find hex
  obtain ⟨hj₀_lt, hj₀_ne⟩ := Nat.find_spec hex
  have hj₀_min : ∀ j : Fin (m + 1), j.val < j₀ → c j = 0 := by
    intro j hj
    by_contra hne
    exact Nat.find_min hex hj ⟨j.2, hne⟩
  have htail_eq : b ^ j₀ * ((c ⟨j₀, hj₀_lt⟩).1 +
      b * ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j₀ < j.val),
        b ^ (j.val - j₀ - 1) * (c j).1) = 0 := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsplit : ∑ j : Fin (m + 1), b ^ j.val * (c j).1 =
        b ^ j₀ * (c ⟨j₀, hj₀_lt⟩).1 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j₀ < j.val), b ^ j.val * (c j).1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨j₀, hj₀_lt⟩)]
      congr 1
      symm
      refine Finset.sum_subset ?_ ?_
      · intro j hj
        have hgt : j₀ < j.val := (Finset.mem_filter.mp hj).2
        exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ j⟩
      · intro j hj hnot
        have hne : j ≠ ⟨j₀, hj₀_lt⟩ := (Finset.mem_erase.mp hj).1
        have hle : j.val ≤ j₀ := by
          by_contra hgt; push Not at hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
        have hlt_j : j.val < j₀ := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
        rw [hj₀_min j hlt_j]; simp
    rw [← hsum0, hsplit]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hgt : j₀ < j.val := (Finset.mem_filter.mp hj).2
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
    have hexp : j₀ + 1 + (j.val - j₀ - 1) = j.val := by omega
    rw [hexp]
  have hinner0 : (c ⟨j₀, hj₀_lt⟩).1 +
      b * ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j₀ < j.val),
        b ^ (j.val - j₀ - 1) * (c j).1 = 0 :=
    (mul_eq_zero.mp htail_eq).resolve_left (pow_ne_zero j₀ hb0)
  have hc0_ne : (c ⟨j₀, hj₀_lt⟩).1 ≠ 0 := fun h => hj₀_ne (Subtype.ext h)
  have hbinv_eq : b⁻¹ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j₀ < j.val),
        b ^ (j.val - j₀ - 1) * (-((c j).1 * (c ⟨j₀, hj₀_lt⟩).1⁻¹)) := by
    have hb_mul : b * (-(∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j₀ < j.val),
        b ^ (j.val - j₀ - 1) * (c j).1) * (c ⟨j₀, hj₀_lt⟩).1⁻¹) = 1 := by
      have h1 : b * ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j₀ < j.val),
          b ^ (j.val - j₀ - 1) * (c j).1 = -(c ⟨j₀, hj₀_lt⟩).1 :=
        eq_neg_of_add_eq_zero_right hinner0
      rw [neg_mul, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_inv_cancel₀ hc0_ne]
    have hinv_u : b⁻¹ = -(∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j₀ < j.val),
        b ^ (j.val - j₀ - 1) * (c j).1) * (c ⟨j₀, hj₀_lt⟩).1⁻¹ := by
      calc b⁻¹ = b⁻¹ * 1 := (mul_one _).symm
        _ = b⁻¹ * (b * (-(∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j₀ < j.val),
              b ^ (j.val - j₀ - 1) * (c j).1) * (c ⟨j₀, hj₀_lt⟩).1⁻¹)) := by rw [hb_mul]
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
    rw [hinv_u, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by simp only [neg_mul, mul_neg, mul_assoc]
  have hM_zero : (0 : D) ∈ M := by
    rw [hM_def]; exact ⟨fun _ => 0, fun _ => E.zero_mem, by simp⟩
  have hM_add : ∀ x y : D, x ∈ M → y ∈ M → x + y ∈ M := by
    intro x y hx hy
    rw [hM_def] at hx hy ⊢
    rcases hx with ⟨c₁, hc₁, rfl⟩; rcases hy with ⟨c₂, hc₂, rfl⟩
    refine ⟨fun i => c₁ i + c₂ i, fun i => E.add_mem (hc₁ i) (hc₂ i), ?_⟩
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hM_rmul : ∀ x e : D, x ∈ M → e ∈ E → x * e ∈ M := by
    intro x e hx he
    rw [hM_def] at hx ⊢
    rcases hx with ⟨c₁, hc₁, rfl⟩
    refine ⟨fun i => c₁ i * e, fun i => E.mul_mem (hc₁ i) he, ?_⟩
    rw [Finset.sum_mul]; simp_rw [mul_assoc]
  rw [hbinv_eq]
  refine Finset.induction_on (Finset.univ.filter (fun j : Fin (m + 1) => j₀ < j.val)) hM_zero
    fun a s ha ih => ?_
  rw [Finset.sum_insert ha]
  refine hM_add _ _ (hM_rmul _ _ (hpowM _) ?_) ih
  exact E.neg_mem (E.mul_mem (c a).2 (hEinv _ (c ⟨j₀, hj₀_lt⟩).2))

/- ### Section 2: Right Ore condition and Weyl division subalgebra `E = ℂ(u, v)` -/

private lemma comm_evalD_x {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) (n : ℕ) (f : ℕ → D) (hf : ∀ k < n + 1, f k ∈ ratSet x) :
    (∑ k ∈ Finset.range (n + 1), f k * d ^ k) * x -
      x * (∑ k ∈ Finset.range (n + 1), f k * d ^ k) =
      ∑ j ∈ Finset.range n, (f (j + 1) * ((j + 1 : ℕ) : D)) * d ^ j := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have h0 : f 0 * d ^ 0 * x - x * (f 0 * d ^ 0) = 0 := by
    simp only [pow_zero, mul_one, ratSet_comm (hf 0 (Nat.zero_lt_succ n)) (ratSet_x x), sub_self]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hfj : f (j + 1) ∈ ratSet x := hf (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj))
  calc f (j + 1) * d ^ (j + 1) * x - x * (f (j + 1) * d ^ (j + 1))
      = f (j + 1) * (d ^ (j + 1) * x - x * d ^ (j + 1)) := by
          rw [mul_sub, mul_assoc, ← mul_assoc x, ← ratSet_comm hfj (ratSet_x x), mul_assoc]
    _ = f (j + 1) * (((j + 1 : ℕ) : D) * d ^ j) := by rw [comm_pow_d_x hdx j]
    _ = (f (j + 1) * ((j + 1 : ℕ) : D)) * d ^ j := by rw [mul_assoc]

private lemma evalD_eq_zero_imp {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) :
    ∀ (n : ℕ) (f : ℕ → D), (∀ k < n, f k ∈ ratSet x) →
      ∑ k ∈ Finset.range n, f k * d ^ k = 0 → ∀ k < n, f k = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ k hk; omega
  | succ n ih =>
    intro f hf h0
    have hcomm0 : ∑ j ∈ Finset.range n, (f (j + 1) * ((j + 1 : ℕ) : D)) * d ^ j = 0 := by
      rw [← comm_evalD_x hdx n f hf, h0, zero_mul, mul_zero, sub_self]
    have hmem : ∀ j < n, f (j + 1) * ((j + 1 : ℕ) : D) ∈ ratSet x := by
      intro j hj
      have hcast : ((j + 1 : ℕ) : D) = algebraMap ℂ D ((j + 1 : ℕ) : ℂ) := by simp
      rw [hcast]
      exact ratSet_mul (hf (j + 1) (Nat.succ_lt_succ hj)) (ratSet_algebraMap x _)
    have hsucc : ∀ j < n, f (j + 1) = 0 := by
      intro j hj
      have hmul0 := ih (fun j => f (j + 1) * ((j + 1 : ℕ) : D)) hmem hcomm0 j hj
      have hne : ((j + 1 : ℕ) : D) ≠ 0 := by
        have hcast : ((j + 1 : ℕ) : D) = algebraMap ℂ D ((j + 1 : ℕ) : ℂ) := by simp
        rw [hcast]
        simpa using (algebraMap ℂ D).injective.ne (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
      exact (mul_eq_zero.mp hmul0).resolve_right hne
    have hf0 : f 0 = 0 := by
      rw [Finset.sum_range_succ'] at h0
      have hsum0 : ∑ j ∈ Finset.range n, f (j + 1) * d ^ (j + 1) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hsucc j (Finset.mem_range.mp hj), zero_mul]
      rw [hsum0, zero_add, pow_zero, mul_one] at h0
      exact h0
    intro k hk
    cases k with
    | zero => exact hf0
    | succ j => exact hsucc j (Nat.lt_of_succ_lt_succ hk)

private def weylBox {D : Type*} [Ring D] [Algebra ℂ D] (u v : D) (m : ℕ) : Submodule ℂ D :=
  Submodule.span ℂ (Set.range fun p : Fin m × Fin m => u ^ p.1.val * v ^ p.2.val)

private lemma weylBox_mono {D : Type*} [Ring D] [Algebra ℂ D] (u v : D) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    weylBox u v m₁ ≤ weylBox u v m₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨(⟨i.val, lt_of_lt_of_le i.2 h⟩, ⟨j.val, lt_of_lt_of_le j.2 h⟩), rfl⟩

private lemma monomial_mem_weylBox {D : Type*} [Ring D] [Algebra ℂ D] (u v : D) {m i j : ℕ}
    (hi : i < m) (hj : j < m) : u ^ i * v ^ j ∈ weylBox u v m :=
  Submodule.subset_span ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩

private lemma weylBox_subset_adjoin {D : Type*} [Ring D] [Algebra ℂ D] (u v : D) (m : ℕ) :
    (weylBox u v m : Set D) ⊆ Algebra.adjoin ℂ ({u, v} : Set D) := by
  intro z hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert u {v})) _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))) _)
  · exact Subalgebra.zero_mem _
  · intro x y _ _ hx hy; exact Subalgebra.add_mem _ hx hy
  · intro c x _ hx; exact Subalgebra.smul_mem _ hx c

private lemma v_mul_pow_u_mem_weylBox {D : Type*} [Ring D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) :
    ∀ (i j m : ℕ), i < m → j + 1 < m → v * (u ^ i * v ^ j) ∈ weylBox u v m := by
  intro i j m hi hj
  cases i with
  | zero =>
    simpa [pow_zero, one_mul, ← pow_succ'] using monomial_mem_weylBox u v hi hj
  | succ i =>
    have hsplit : v * (u ^ (i + 1) * v ^ j) =
        u ^ (i + 1) * v ^ (j + 1) + ((i + 1 : ℕ) : ℂ) • (u ^ i * v ^ j) := by
      have hc := comm_d_pow_x hvu i
      have h1 : v * u ^ (i + 1) = u ^ (i + 1) * v + ((i + 1 : ℕ) : D) * u ^ i := by
        rw [eq_add_of_sub_eq hc, add_comm]
      rw [← mul_assoc, h1, add_mul, mul_assoc (u ^ (i + 1)), ← pow_succ',
        Algebra.smul_def, map_natCast, mul_assoc]
    rw [hsplit]
    exact Submodule.add_mem _ (monomial_mem_weylBox u v hi hj)
      (Submodule.smul_mem _ _ (monomial_mem_weylBox u v (by omega) (by omega)))

private lemma weylBox_mul_mem {D : Type*} [Ring D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) {d m : ℕ} {a b : D}
    (ha : a ∈ weylBox u v d) (hb : b ∈ weylBox u v m) :
    a * b ∈ weylBox u v (m + 2 * d) := by
  have hu_mul : ∀ {k : ℕ} {z : D}, z ∈ weylBox u v k → u * z ∈ weylBox u v (k + 1) := by
    intro k z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      rw [← mul_assoc, ← pow_succ']
      exact monomial_mem_weylBox u v (by omega) (by omega)
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  have hv_mul : ∀ {k : ℕ} {z : D}, z ∈ weylBox u v k → v * z ∈ weylBox u v (k + 1) := by
    intro k z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      exact v_mul_pow_u_mem_weylBox hvu i.val j.val (k + 1) (by omega) (by omega)
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  have hupow : ∀ (i k : ℕ) {z : D}, z ∈ weylBox u v k → u ^ i * z ∈ weylBox u v (k + i) := by
    intro i
    induction i with
    | zero => intro k z hz; simpa using hz
    | succ i ih =>
      intro k z hz
      rw [pow_succ', mul_assoc]
      simpa [Nat.add_assoc] using hu_mul (ih k hz)
  have hvpow : ∀ (j k : ℕ) {z : D}, z ∈ weylBox u v k → v ^ j * z ∈ weylBox u v (k + j) := by
    intro j
    induction j with
    | zero => intro k z hz; simpa using hz
    | succ j ih =>
      intro k z hz
      rw [pow_succ', mul_assoc]
      simpa [Nat.add_assoc] using hv_mul (ih k hz)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [mul_assoc]
    have h1 := hvpow j.val m hb
    have h2 := hupow i.val _ h1
    exact weylBox_mono u v (by omega : m + j.val + i.val ≤ m + 2 * d) h2
  · simp
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

private lemma exists_weylBox_of_mem_adjoin {D : Type*} [Ring D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) {z : D} (hz : z ∈ Algebra.adjoin ℂ ({u, v} : Set D)) :
    ∃ d : ℕ, z ∈ weylBox u v d := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with hyu | h
    · rw [hyu]
      exact ⟨2, by simpa using monomial_mem_weylBox u v (m := 2) (i := 1) (j := 0) (by omega) (by omega)⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨2, by simpa using monomial_mem_weylBox u v (m := 2) (i := 0) (j := 1) (by omega) (by omega)⟩
  · intro c
    refine ⟨1, ?_⟩
    have h1 : (1 : D) ∈ weylBox u v 1 := by
      simpa using monomial_mem_weylBox u v (m := 1) (i := 0) (j := 0) (by omega) (by omega)
    simpa [Algebra.smul_def] using Submodule.smul_mem _ c h1
  · intro a b _ _ ⟨d₁, ha⟩ ⟨d₂, hb⟩
    exact ⟨max d₁ d₂, Submodule.add_mem _ (weylBox_mono u v (le_max_left _ _) ha)
      (weylBox_mono u v (le_max_right _ _) hb)⟩
  · intro a b _ _ ⟨d₁, ha⟩ ⟨d₂, hb⟩
    exact ⟨d₂ + 2 * d₁, weylBox_mul_mem hvu ha hb⟩

private lemma weylMonomials_linearIndependent {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) (m : ℕ) :
    LinearIndependent ℂ (fun p : Fin m × Fin m => u ^ p.1.val * v ^ p.2.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨i₀, j₀⟩
  have hsum : ∑ j ∈ Finset.range m,
      (if hj : j < m then ∑ i : Fin m, c (i, ⟨j, hj⟩) • u ^ i.val else 0) * v ^ j = 0 := by
    rw [← hc, Fintype.sum_prod_type_right]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.2, ↓reduceDIte, Finset.sum_mul, Algebra.smul_def, mul_assoc]
  have hmem : ∀ j < m,
      (if hj : j < m then ∑ i : Fin m, c (i, ⟨j, hj⟩) • u ^ i.val else 0) ∈ ratSet u := by
    intro j hj
    simp only [hj, ↓reduceDIte]
    exact ratSet_sum Finset.univ _ fun i _ => ratSet_smul _ (ratSet_pow (ratSet_x u) i.val)
  have hrow0 := evalD_eq_zero_imp hvu m _ hmem hsum j₀.val j₀.2
  simp only [j₀.2, ↓reduceDIte] at hrow0
  let p : Polynomial ℂ := ∑ i : Fin m, Polynomial.monomial i.val (c (i, j₀))
  have hp_eval : Polynomial.aeval u p = 0 := by
    rw [← hrow0]
    simp only [p, map_sum, Polynomial.aeval_monomial, Algebra.smul_def]
  have hp0 : p = 0 := by
    by_contra hne
    exact aeval_ne_zero_of_ne_zero hvu p hne hp_eval
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff i₀.val) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i₀] at hcoeff
  · simpa using hcoeff
  · intro i _ hi
    have hne : i.val ≠ i₀.val := fun h => hi (Fin.ext h)
    simp [hne]
  · intro hn; exact absurd (Finset.mem_univ i₀) hn

private lemma finrank_weylBox {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) (m : ℕ) :
    Module.finrank ℂ (weylBox u v m) = m * m := by
  have hli := weylMonomials_linearIndependent hvu m
  have hcard : Fintype.card (Fin m × Fin m) = m * m := by simp
  rw [weylBox, finrank_span_eq_card hli, hcard]

private lemma right_ore_weyl {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) {a b : D}
    (ha : a ∈ Algebra.adjoin ℂ ({u, v} : Set D))
    (hb : b ∈ Algebra.adjoin ℂ ({u, v} : Set D)) (hb0 : b ≠ 0) :
    ∃ x ∈ Algebra.adjoin ℂ ({u, v} : Set D),
      ∃ y ∈ Algebra.adjoin ℂ ({u, v} : Set D), x ≠ 0 ∧ a * x = b * y := by
  obtain ⟨d₁, ha₁⟩ := exists_weylBox_of_mem_adjoin hvu ha
  obtain ⟨d₂, hb₂⟩ := exists_weylBox_of_mem_adjoin hvu hb
  set d := max d₁ d₂
  have ha_d : a ∈ weylBox u v d := weylBox_mono u v (le_max_left _ _) ha₁
  have hb_d : b ∈ weylBox u v d := weylBox_mono u v (le_max_right _ _) hb₂
  set m := 6 * d + 1
  let W₁ := weylBox u v m
  let W₂ := weylBox u v (m + 2 * d)
  have : FiniteDimensional ℂ W₁ :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : FiniteDimensional ℂ W₂ :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let T : (W₁ × W₁) →ₗ[ℂ] W₂ :=
    { toFun := fun p => ⟨a * p.1.1 - b * p.2.1,
        Submodule.sub_mem _ (weylBox_mul_mem hvu ha_d p.1.2) (weylBox_mul_mem hvu hb_d p.2.2)⟩
      map_add' := fun p q => Subtype.ext (by
        change a * (p.1.1 + q.1.1) - b * (p.2.1 + q.2.1) =
          (a * p.1.1 - b * p.2.1) + (a * q.1.1 - b * q.2.1)
        rw [mul_add, mul_add]; abel)
      map_smul' := fun c p => Subtype.ext (by
        change a * (c • p.1.1) - b * (c • p.2.1) = c • (a * p.1.1 - b * p.2.1)
        rw [mul_smul_comm, mul_smul_comm, smul_sub]) }
  have hlt : Module.finrank ℂ W₂ < Module.finrank ℂ (W₁ × W₁) := by
    rw [Module.finrank_prod, finrank_weylBox hvu, finrank_weylBox hvu]
    dsimp only [m]
    nlinarith
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ W₂ :=
      Submodule.finrank_le _
    omega
  have hex_ker : ∃ p : W₁ × W₁, T p = 0 ∧ p ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : LinearMap.ker T = ⊥ := by
      ext p
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨fun hp => by by_contra hne; exact hne (hall p hp), fun hp => by simp [hp]⟩
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨⟨x, y⟩, hker, hne⟩ := hex_ker
  have heq : a * x.1 = b * y.1 := sub_eq_zero.mp (congrArg Subtype.val hker)
  have hx0 : x.1 ≠ 0 := by
    intro hx
    rw [hx, mul_zero] at heq
    have hy0 : y.1 = 0 := (mul_eq_zero.mp heq.symm).resolve_left hb0
    exact hne (Prod.ext (Subtype.ext hx) (Subtype.ext hy0))
  exact ⟨x.1, weylBox_subset_adjoin u v m x.2, y.1, weylBox_subset_adjoin u v m y.2, hx0, heq⟩

private def weylDivSubalgebra {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) : Subalgebra ℂ D where
  carrier := {z : D | ∃ a ∈ Algebra.adjoin ℂ ({u, v} : Set D),
    ∃ b ∈ Algebra.adjoin ℂ ({u, v} : Set D), b ≠ 0 ∧ z = a * b⁻¹}
  one_mem' := ⟨1, Subalgebra.one_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  zero_mem' := ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  algebraMap_mem' c := ⟨algebraMap ℂ D c, Subalgebra.algebraMap_mem _ c,
    1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, hc₁0, hcomm⟩ := right_ore_weyl hvu hb₁ hb₂ hb₂0
    have hbc0 : b₁ * c₁ ≠ 0 := mul_ne_zero hb₁0 hc₁0
    have hc₂0 : c₂ ≠ 0 := fun h => hbc0 (by rw [hcomm, h, mul_zero])
    refine ⟨a₁ * c₁ + a₂ * c₂, Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha₁ hc₁)
      (Subalgebra.mul_mem _ ha₂ hc₂), b₁ * c₁, Subalgebra.mul_mem _ hb₁ hc₁, hbc0, ?_⟩
    rw [add_mul, mul_inv_rev]
    congr 1
    · rw [← mul_assoc, mul_assoc a₁, mul_inv_cancel₀ hc₁0, mul_one]
    · rw [← mul_inv_rev, hcomm, mul_inv_rev, ← mul_assoc, mul_assoc a₂, mul_inv_cancel₀ hc₂0, mul_one]
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
    obtain ⟨c, hc, d, hd, hc0, hcomm⟩ := right_ore_weyl hvu ha₂ hb₁ hb₁0
    refine ⟨a₁ * d, Subalgebra.mul_mem _ ha₁ hd, b₂ * c, Subalgebra.mul_mem _ hb₂ hc,
      mul_ne_zero hb₂0 hc0, ?_⟩
    have hinv_comm : b₁⁻¹ * a₂ = d * c⁻¹ := by
      calc b₁⁻¹ * a₂ = b₁⁻¹ * (a₂ * c) * c⁻¹ := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
        _ = b₁⁻¹ * (b₁ * d) * c⁻¹ := by rw [hcomm]
        _ = d * c⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hb₁0, one_mul]
    calc a₁ * b₁⁻¹ * (a₂ * b₂⁻¹)
        = a₁ * (b₁⁻¹ * a₂) * b₂⁻¹ := by simp only [mul_assoc]
      _ = a₁ * (d * c⁻¹) * b₂⁻¹ := by rw [hinv_comm]
      _ = a₁ * d * (b₂ * c)⁻¹ := by rw [mul_inv_rev]; simp only [mul_assoc]

private lemma weylDivSubalgebra_inv_mem {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) {z : D} (hz : z ∈ weylDivSubalgebra hvu) :
    z⁻¹ ∈ weylDivSubalgebra hvu := by
  by_cases hz0 : z = 0
  · rw [hz0, inv_zero]; exact Subalgebra.zero_mem _
  · rcases hz with ⟨a, ha, b, hb, hb0, rfl⟩
    have ha0 : a ≠ 0 := fun h => hz0 (by simp [h])
    exact ⟨b, hb, a, ha, ha0, by rw [mul_inv_rev, inv_inv]⟩

/- ### Section 3: Gauss lemma, bivariate polynomial swap, and Lüroth's theorem for `ℂ(t)^G` -/

private lemma dvd_of_isPrimitive_of_dvd_C_mul {p q : Polynomial (Polynomial ℂ)} {s : Polynomial ℂ}
    (hp : p.IsPrimitive) (hs : s ≠ 0) (hdvd : p ∣ Polynomial.C s * q) : p ∣ q := by
  rcases hdvd with ⟨r, hr⟩
  have h1 : Polynomial.C s ∣ p * r := ⟨q, hr.symm⟩
  have h2 : s ∣ (p * r).content := Polynomial.dvd_content_iff_C_dvd.mpr h1
  have h3 : Associated (p * r).content (p.content * r.content) := Polynomial.associated_content_mul p r
  rw [hp.content_eq_one, one_mul] at h3
  have h4 : s ∣ r.content := h2.trans h3.dvd
  obtain ⟨r', hr'⟩ := Polynomial.dvd_content_iff_C_dvd.mp h4
  refine ⟨r', ?_⟩
  have hmul : Polynomial.C s * q = Polynomial.C s * (p * r') := by rw [hr, hr']; ring
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hs) hmul

private noncomputable def swapPoly : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

private lemma swapPoly_C (p : Polynomial ℂ) : swapPoly (Polynomial.C p) = p.map Polynomial.C := by
  simp [swapPoly]

private lemma swapPoly_X : swapPoly Polynomial.X = Polynomial.C Polynomial.X := by
  simp [swapPoly]

private lemma swapPoly_map_C (p : Polynomial ℂ) : swapPoly (p.map Polynomial.C) = Polynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add a b iha ihb => simp [Polynomial.map_add, map_add, iha, ihb]
  | monomial n c =>
    change Polynomial.eval₂ (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)
      ((Polynomial.monomial n c).map Polynomial.C) = _
    rw [Polynomial.map_monomial, Polynomial.eval₂_monomial]
    change Polynomial.map Polynomial.C (Polynomial.C c) * (Polynomial.C Polynomial.X) ^ n = _
    rw [Polynomial.map_C, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma swapPoly_involutive (F : Polynomial (Polynomial ℂ)) : swapPoly (swapPoly F) = F := by
  induction F using Polynomial.induction_on' with
  | add a b iha ihb => simp [map_add, iha, ihb]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, swapPoly_C, swapPoly_X,
      map_mul, map_pow, swapPoly_map_C, swapPoly_C, Polynomial.map_X]

private lemma swapPoly_injective : Function.Injective swapPoly :=
  Function.LeftInverse.injective swapPoly_involutive

private lemma coeff_swapPoly_coeff (F : Polynomial (Polynomial ℂ)) (i j : ℕ) :
    ((swapPoly F).coeff j).coeff i = (F.coeff i).coeff j := by
  induction F using Polynomial.induction_on' generalizing i j with
  | add a b iha ihb => simp [map_add, iha, ihb]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, swapPoly_C, swapPoly_X,
      ← Polynomial.C_pow, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hni : n = i
    · subst hni; simp
    · have hin : i ≠ n := Ne.symm hni; simp [hin]

private lemma natDegree_coeff_le_natDegree_swapPoly (F : Polynomial (Polynomial ℂ)) (i : ℕ) :
    (F.coeff i).natDegree ≤ (swapPoly F).natDegree := by
  by_cases h0 : F.coeff i = 0
  · simp [h0]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    intro hzero
    have h1 := congrArg (fun q : Polynomial ℂ => q.coeff i) hzero
    rw [coeff_swapPoly_coeff, Polynomial.coeff_zero] at h1
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 h1

private lemma natDegree_swapPoly_le (F : Polynomial (Polynomial ℂ)) {m : ℕ}
    (h : ∀ i, (F.coeff i).natDegree ≤ m) : (swapPoly F).natDegree ≤ m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  ext i
  rw [coeff_swapPoly_coeff, Polynomial.coeff_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h i) hj)

private lemma exists_luroth_generator {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (G : Subgroup (D ≃ₐ[ℂ] D)) [Finite G]
    {t s : D} (hst : s * t - t * s = 1)
    (hG_t : ∀ g : G, (g : D ≃ₐ[ℂ] D) t ∈ ratSet t) :
    ∃ u : D, u ∈ ratSet t ∧ (∀ g : G, (g : D ≃ₐ[ℂ] D) u = u) ∧
      (∀ c : ℂ, u ≠ algebraMap ℂ D c) ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ Nat.card G ∧
        ∀ z ∈ ratSet t, ∃ c : Fin m → D, (∀ i, c i ∈ ratSet u) ∧ z = ∑ i : Fin m, t ^ i.val * c i := by
  classical
  let : Fintype G := Fintype.ofFinite G
  -- G acts on K := RatField t
  have hG_rat : ∀ (g : G) {z : D}, z ∈ ratSet t → (g : D ≃ₐ[ℂ] D) z ∈ ratSet t := by
    intro g z hz
    obtain ⟨p, q, hq, rfl⟩ := hz
    have hpow : ∀ r : Polynomial ℂ, (g : D ≃ₐ[ℂ] D) (Polynomial.aeval t r) ∈ ratSet t := by
      intro r
      induction r using Polynomial.induction_on' with
      | add a b iha ihb => simp only [map_add]; exact ratSet_add iha ihb
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, map_mul, AlgEquiv.commutes, map_pow]
        exact ratSet_mul (ratSet_algebraMap t c) (ratSet_pow (hG_t g) k)
    rw [map_mul, map_inv₀]
    exact ratSet_mul (hpow p) (ratSet_inv (hpow q))
  let gMap (g : G) : RatField t →+* RatField t :=
    { toFun := fun z => ⟨(g : D ≃ₐ[ℂ] D) z.1, hG_rat g z.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  let L : Subfield (RatField t) :=
    { carrier := {z : RatField t | ∀ g : G, (g : D ≃ₐ[ℂ] D) z.1 = z.1}
      mul_mem' := fun {a b} ha hb g => by
        change (g : D ≃ₐ[ℂ] D) (a.1 * b.1) = a.1 * b.1; rw [map_mul, ha g, hb g]
      one_mem' := fun g => map_one _
      add_mem' := fun {a b} ha hb g => by
        change (g : D ≃ₐ[ℂ] D) (a.1 + b.1) = a.1 + b.1; rw [map_add, ha g, hb g]
      zero_mem' := fun g => map_zero _
      neg_mem' := fun {a} ha g => by
        change (g : D ≃ₐ[ℂ] D) (-a.1) = -a.1; rw [map_neg, ha g]
      inv_mem' := fun {a} ha g => by
        change (g : D ≃ₐ[ℂ] D) a.1⁻¹ = a.1⁻¹; rw [map_inv₀, ha g] }
  let tK : RatField t := ⟨t, ratSet_x t⟩
  let gElem (g : G) : RatField t := ⟨(g : D ≃ₐ[ℂ] D) t, hG_t g⟩
  -- Monic polynomial P_G over K of degree |G| with G-invariant coefficients and root tK
  let PG : Polynomial (RatField t) :=
    ∏ g : G, ((Polynomial.X : Polynomial (RatField t)) - Polynomial.C (gElem g))
  have hPG_monic : PG.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hPG_deg : PG.natDegree = Nat.card G := by
    dsimp only [PG]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp [Nat.card_eq_fintype_card]
  have hPG_root : PG.eval tK = 0 := by
    dsimp only [PG]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    apply Subtype.ext
    change t - (1 : G).1 t = 0
    rw [Subgroup.coe_one, AlgEquiv.one_apply, sub_self]
  have hPG_inv : ∀ (h : G), PG.map (gMap h) = PG := by
    intro h
    change Polynomial.mapRingHom (gMap h) PG = PG
    dsimp only [PG]
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    change ((Polynomial.X : Polynomial (RatField t)) - Polynomial.C (gElem g)).map (gMap h) =
      (Polynomial.X : Polynomial (RatField t)) - Polynomial.C (gElem (h * g))
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hPG_coeff_mem : ∀ k : ℕ, PG.coeff k ∈ L := by
    intro k h
    have := congrArg (fun q : Polynomial (RatField t) => q.coeff k) (hPG_inv h)
    rw [Polynomial.coeff_map] at this
    exact congrArg Subtype.val this
  let PL : Polynomial L :=
    ∑ k ∈ Finset.range (Nat.card G + 1), Polynomial.monomial k (⟨PG.coeff k, hPG_coeff_mem k⟩ : L)
  have hPL_map : PL.map (algebraMap L (RatField t)) = PG := by
    ext k
    simp only [PL, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      map_sum]
    by_cases hk : k < Nat.card G + 1
    · rw [Finset.sum_eq_single k]
      · simp; rfl
      · intro b _ hbk; simp [hbk]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · have hgt : PG.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
      simp [hbk]
  have hPL_monic : PL.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : PL.natDegree = Nat.card G := by
      have := Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective L (RatField t)) PL
      rw [hPL_map, hPG_deg] at this
      exact this.symm
    rw [hdeg]
    apply Subtype.ext
    have h1 := congrArg (fun q : Polynomial (RatField t) => q.coeff (Nat.card G)) hPL_map
    rw [Polynomial.coeff_map] at h1
    change (algebraMap L (RatField t)) (PL.coeff (Nat.card G)) = 1
    rw [h1, ← hPG_deg]
    exact hPG_monic.leadingCoeff
  have hPL_deg : PL.natDegree = Nat.card G := by
    have := Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective L (RatField t)) PL
    rw [hPL_map, hPG_deg] at this; exact this.symm
  have hPL_aeval : Polynomial.aeval tK PL = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hPL_map, hPG_root]
  have hint : IsIntegral L tK := ⟨PL, hPL_monic, by
    rw [Polynomial.eval₂_eq_eval_map, hPL_map, hPG_root]⟩
  -- Minimal polynomial M of tK over L
  set M : Polynomial L := minpoly L tK
  have hM_monic : M.Monic := minpoly.monic hint
  have hM_ne : M ≠ 0 := hM_monic.ne_zero
  have hM_pos : 1 ≤ M.natDegree := minpoly.natDegree_pos hint
  have hM_dvd_PL : M ∣ PL := minpoly.dvd L tK hPL_aeval
  have hM_le_card : M.natDegree ≤ Nat.card G := by
    rw [← hPL_deg]
    exact Polynomial.natDegree_le_of_dvd hM_dvd_PL hPL_monic.ne_zero
  -- Some coefficient of M is not in ℂ
  have hex_coeff : ∃ k₀ : ℕ, k₀ < M.natDegree ∧ ∀ c : ℂ, (M.coeff k₀).1.1 ≠ algebraMap ℂ D c := by
    by_contra hall
    push Not at hall
    have hall' : ∀ k : ℕ, ∃ c : ℂ, (M.coeff k).1.1 = algebraMap ℂ D c := by
      intro k
      by_cases hk : k < M.natDegree
      · exact hall k hk
      · by_cases heq : k = M.natDegree
        · subst heq; refine ⟨1, ?_⟩
          have : M.coeff M.natDegree = 1 := hM_monic.leadingCoeff
          rw [this]; exact (map_one _).symm
        · refine ⟨0, ?_⟩
          have hgt : M.natDegree < k := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; exact (map_zero _).symm
    choose c hc using hall'
    let pC : Polynomial ℂ := ∑ k ∈ Finset.range (M.natDegree + 1), Polynomial.monomial k (c k)
    have hpC_ne : pC ≠ 0 := by
      intro h0
      have := congrArg (fun q : Polynomial ℂ => q.coeff M.natDegree) h0
      simp only [pC, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single M.natDegree] at this
      · simp only [↓reduceIte] at this
        have h1 : (M.coeff M.natDegree).1.1 = 1 := by
          have : M.coeff M.natDegree = 1 := hM_monic.leadingCoeff
          rw [this]; rfl
        rw [hc M.natDegree, this, map_zero] at h1
        exact zero_ne_one h1
      · intro b _ hb; simp [hb]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hn
    have hpC_eval : Polynomial.aeval t pC = 0 := by
      have hM0 : Polynomial.aeval tK M = 0 := minpoly.aeval L tK
      have hval := congrArg Subtype.val hM0
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hval
      simp only [pC, map_sum, Polynomial.aeval_monomial]
      have hval_sum : ∀ (S : Finset ℕ) (f : ℕ → RatField t),
          (∑ k ∈ S, f k).1 = ∑ k ∈ S, (f k).1 := by
        intro S f
        refine Finset.induction_on S (by rfl) fun a s ha ih => ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((f a).1 + ·) ih
      have hsum_eq : (∑ k ∈ Finset.range (M.natDegree + 1), algebraMap ℂ D (c k) * t ^ k) =
          (∑ k ∈ Finset.range (M.natDegree + 1), (M.coeff k).1 * tK ^ k).1 := by
        rw [hval_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change algebraMap ℂ D (c k) * t ^ k = (M.coeff k).1.1 * t ^ k
        rw [hc k]
      rw [hsum_eq]
      exact hval
    exact aeval_ne_zero_of_ne_zero hst pC hpC_ne hpC_eval
  obtain ⟨k₀, hk₀_lt, hk₀_notC⟩ := hex_coeff
  set uL : L := M.coeff k₀
  set u : D := uL.1.1
  have hu_rat : u ∈ ratSet t := uL.1.2
  have hu_inv : ∀ g : G, (g : D ≃ₐ[ℂ] D) u = u := uL.2
  -- Write u = aeval t p * (aeval t q)⁻¹ with coprime p, q
  have ⟨p_raw, q_raw, hq_raw_aeval, hu_raw⟩ := hu_rat
  have hq_raw_ne : q_raw ≠ 0 := fun h => hq_raw_aeval (by simp [h])
  obtain ⟨g_pq, p, q, hg_pq_ne, hq_ne, hp_raw, hq_raw, hcop⟩ := exists_coprime_pair (p := p_raw) hq_raw_ne
  have hq_aeval : Polynomial.aeval t q ≠ 0 := aeval_ne_zero_of_ne_zero hst q hq_ne
  have hu_eq : u = Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹ := by
    have hg_aeval : Polynomial.aeval t g_pq ≠ 0 := aeval_ne_zero_of_ne_zero hst g_pq hg_pq_ne
    rw [hu_raw, hp_raw, hq_raw, map_mul, map_mul, mul_inv_rev]
    calc Polynomial.aeval t g_pq * Polynomial.aeval t p *
            ((Polynomial.aeval t q)⁻¹ * (Polynomial.aeval t g_pq)⁻¹)
        = Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹ *
            (Polynomial.aeval t g_pq * (Polynomial.aeval t g_pq)⁻¹) := by
          rw [aeval_comm t g_pq p, mul_assoc (Polynomial.aeval t p),
            ← mul_assoc (Polynomial.aeval t g_pq), aeval_comm_inv t g_pq q]
          simp only [mul_assoc]
      _ = Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹ := by
          rw [mul_inv_cancel₀ hg_aeval, mul_one]
  set m := max p.natDegree q.natDegree
  have hm_pos : 1 ≤ m := by
    by_contra h0
    dsimp only [m] at h0
    have hp0 : p.natDegree = 0 := by omega
    have hq0 : q.natDegree = 0 := by omega
    have hpC := Polynomial.eq_C_of_natDegree_eq_zero hp0
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq0
    have hp_ev : Polynomial.aeval t p = algebraMap ℂ D (p.coeff 0) := by
      conv_lhs => rw [hpC]
      exact Polynomial.aeval_C _ _
    have hq_ev : Polynomial.aeval t q = algebraMap ℂ D (q.coeff 0) := by
      conv_lhs => rw [hqC]
      exact Polynomial.aeval_C _ _
    apply hk₀_notC (p.coeff 0 * (q.coeff 0)⁻¹)
    rw [hu_eq, hp_ev, hq_ev, map_mul, map_inv₀]
  -- Construct F_L(X) = p(X) - uL * q(X) in L[X]
  let algCL : ℂ →+* L :=
    { toFun := fun c => ⟨⟨algebraMap ℂ D c, ratSet_algebraMap t c⟩,
        fun g => AlgEquiv.commutes (g : D ≃ₐ[ℂ] D) c⟩
      map_one' := Subtype.ext (Subtype.ext (map_one _))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul _ _ _))
      map_zero' := Subtype.ext (Subtype.ext (map_zero _))
      map_add' := fun a b => Subtype.ext (Subtype.ext (map_add _ _ _)) }
  let FL : Polynomial L := p.map algCL - Polynomial.C uL * q.map algCL
  have hFL_aeval : Polynomial.aeval tK FL = 0 := by
    apply Subtype.ext
    have hmap_eval : ∀ r : Polynomial ℂ,
        (Polynomial.aeval tK (r.map algCL)).1 = Polynomial.aeval t r := by
      intro r
      induction r using Polynomial.induction_on' with
      | add a b iha ihb =>
        rw [Polynomial.map_add, map_add, map_add]
        exact congrArg₂ (· + ·) iha ihb
      | monomial k c =>
        simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
        rfl
    dsimp only [FL]
    rw [map_sub, map_mul, Polynomial.aeval_C]
    change (Polynomial.aeval tK (p.map algCL)).1 - u * (Polynomial.aeval tK (q.map algCL)).1 = 0
    rw [hmap_eval p, hmap_eval q, hu_eq, mul_assoc, inv_mul_cancel₀ hq_aeval, mul_one, sub_self]
  have hM_dvd_FL : M ∣ FL := minpoly.dvd L tK hFL_aeval
  -- Lift M to primitive M₀ ∈ (Polynomial ℂ)[X] and F₀ = p(X) q(T) - q(X) p(T)
  have hM_rat : ∀ i : ℕ, ∃ a b : Polynomial ℂ, b ≠ 0 ∧
      (M.coeff i).1.1 = Polynomial.aeval t a * (Polynomial.aeval t b)⁻¹ := by
    intro i
    obtain ⟨a, b, hb, hab⟩ := (M.coeff i).1.2
    exact ⟨a, b, fun h0 => hb (by simp [h0]), hab⟩
  choose aM bM hbM_ne hM_eq using hM_rat
  let B : Polynomial ℂ := ∏ i ∈ Finset.range (M.natDegree + 1), bM i
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hbM_ne i
  let H_coeff : ℕ → Polynomial ℂ := fun i =>
    if i < M.natDegree + 1 then
      aM i * ∏ j ∈ (Finset.range (M.natDegree + 1)).erase i, bM j
    else 0
  have hH_aeval : ∀ i : ℕ, Polynomial.aeval t (H_coeff i) = Polynomial.aeval t B * (M.coeff i).1.1 := by
    intro i
    by_cases hi : i < M.natDegree + 1
    · dsimp only [H_coeff]; rw [if_pos hi]
      have hB_split : B = bM i * ∏ j ∈ (Finset.range (M.natDegree + 1)).erase i, bM j :=
        (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)).symm
      have hb_aeval : Polynomial.aeval t (bM i) ≠ 0 := aeval_ne_zero_of_ne_zero hst _ (hbM_ne i)
      rw [hM_eq i, hB_split, map_mul, map_mul]
      calc Polynomial.aeval t (aM i) * Polynomial.aeval t (∏ j ∈ (Finset.range (M.natDegree + 1)).erase i, bM j)
          = Polynomial.aeval t (∏ j ∈ (Finset.range (M.natDegree + 1)).erase i, bM j) *
              Polynomial.aeval t (aM i) := aeval_comm t _ _
        _ = Polynomial.aeval t (bM i) *
              Polynomial.aeval t (∏ j ∈ (Finset.range (M.natDegree + 1)).erase i, bM j) *
              (Polynomial.aeval t (aM i) * (Polynomial.aeval t (bM i))⁻¹) := by
            rw [aeval_comm t (bM i), mul_assoc, ← mul_assoc (Polynomial.aeval t (bM i)),
              aeval_comm t (bM i), mul_assoc (Polynomial.aeval t (aM i)),
              mul_inv_cancel₀ hb_aeval, mul_one]
    · dsimp only [H_coeff]; rw [if_neg hi, map_zero]
      have hgt : M.natDegree < i := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      change 0 = Polynomial.aeval t B * 0
      rw [mul_zero]
  let H : Polynomial (Polynomial ℂ) :=
    ∑ i ∈ Finset.range (M.natDegree + 1), Polynomial.monomial i (H_coeff i)
  have hH_coeff : ∀ i : ℕ, H.coeff i = H_coeff i := by
    intro i
    simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i < M.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hn; exact absurd (Finset.mem_range.mpr hi) hn
    · rw [Finset.sum_eq_zero fun b hb => by
        have hbi : b ≠ i := by have := Finset.mem_range.mp hb; omega
        simp [hbi]]
      dsimp only [H_coeff]; rw [if_neg hi]
  have hH_lead : H.coeff M.natDegree = B := by
    apply aeval_injective hst
    rw [hH_coeff, hH_aeval]
    have : M.coeff M.natDegree = 1 := hM_monic.leadingCoeff
    rw [this]; change Polynomial.aeval t B * 1 = Polynomial.aeval t B; rw [mul_one]
  have hH_deg : H.natDegree = M.natDegree := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hH_lead]; exact hB_ne))
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hH_coeff]; dsimp only [H_coeff]; rw [if_neg (by omega)]
  let M₀ : Polynomial (Polynomial ℂ) := H.primPart
  have hM₀_prim : M₀.IsPrimitive := Polynomial.isPrimitive_primPart H
  have hM₀_deg : M₀.natDegree = M.natDegree := by rw [Polynomial.natDegree_primPart, hH_deg]
  have hH_eq_cM₀ : H = Polynomial.C H.content * M₀ := Polynomial.eq_C_content_mul_primPart H
  have hH_ne : H ≠ 0 := by intro h0; rw [h0, Polynomial.coeff_zero] at hH_lead; exact hB_ne hH_lead.symm
  have hcH_ne : H.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hH_ne
  -- Show m ≤ (swapPoly M₀).natDegree
  have hm_le_swapM₀ : m ≤ (swapPoly M₀).natDegree := by
    have hcoeff_rel : p * M₀.coeff M.natDegree = q * M₀.coeff k₀ := by
      have h1 : H.coeff k₀ = H.content * M₀.coeff k₀ := by
        have := congrArg (fun r => r.coeff k₀) hH_eq_cM₀
        simpa [Polynomial.coeff_C_mul] using this
      have h2 : H.coeff M.natDegree = H.content * M₀.coeff M.natDegree := by
        have := congrArg (fun r => r.coeff M.natDegree) hH_eq_cM₀
        simpa [Polynomial.coeff_C_mul] using this
      have haeval_eq : Polynomial.aeval t (p * B) = Polynomial.aeval t (q * H.coeff k₀) := by
        rw [hH_coeff, map_mul, map_mul, hH_aeval k₀]
        change Polynomial.aeval t p * Polynomial.aeval t B =
          Polynomial.aeval t q * (Polynomial.aeval t B * u)
        rw [hu_eq, ← mul_assoc, aeval_comm t q B, mul_assoc (Polynomial.aeval t B),
          ← mul_assoc (Polynomial.aeval t q), aeval_comm t q p, mul_assoc,
          mul_inv_cancel₀ hq_aeval, mul_one, aeval_comm t B p]
      have hpoly_eq : p * B = q * H.coeff k₀ := aeval_injective hst haeval_eq
      rw [← hH_lead, h2, h1] at hpoly_eq
      have h3 : H.content * (p * M₀.coeff M.natDegree) = H.content * (q * M₀.coeff k₀) := by
        linear_combination hpoly_eq
      exact mul_left_cancel₀ hcH_ne h3
    have hM₀_d_ne : M₀.coeff M.natDegree ≠ 0 := by
      rw [← hM₀_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hM₀_prim.ne_zero
    have hq_dvd : q ∣ M₀.coeff M.natDegree := hcop.symm.dvd_of_dvd_mul_left ⟨M₀.coeff k₀, hcoeff_rel⟩
    have hq_deg_le : q.natDegree ≤ (M₀.coeff M.natDegree).natDegree :=
      Polynomial.natDegree_le_of_dvd hq_dvd hM₀_d_ne
    have hp_deg_le : p.natDegree ≤ (swapPoly M₀).natDegree := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · have hM₀_k_ne : M₀.coeff k₀ ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hcoeff_rel
          exact mul_ne_zero hp0 hM₀_d_ne hcoeff_rel
        have hp_dvd : p ∣ M₀.coeff k₀ := hcop.dvd_of_dvd_mul_left ⟨M₀.coeff M.natDegree, hcoeff_rel.symm⟩
        exact (Polynomial.natDegree_le_of_dvd hp_dvd hM₀_k_ne).trans
          (natDegree_coeff_le_natDegree_swapPoly M₀ k₀)
    exact max_le hp_deg_le (hq_deg_le.trans (natDegree_coeff_le_natDegree_swapPoly M₀ M.natDegree))
  -- Build F₀(T, X) = p(X) * q(T) - q(X) * p(T)
  let F₀ : Polynomial (Polynomial ℂ) := p.map Polynomial.C * Polynomial.C q - q.map Polynomial.C * Polynomial.C p
  have hF₀_swap_deg : (swapPoly F₀).natDegree ≤ m := by
    refine natDegree_swapPoly_le F₀ fun i => ?_
    have hci : F₀.coeff i = Polynomial.C (p.coeff i) * q - Polynomial.C (q.coeff i) * p := by
      simp [F₀, Polynomial.coeff_mul_C, Polynomial.coeff_map, mul_comm]
    rw [hci]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (le_max_right _ _)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (le_max_left _ _)
  -- Show M₀ ∣ F₀ via Gauss's lemma
  have hM₀_dvd_F₀ : M₀ ∣ F₀ := by
    rcases hM_dvd_FL with ⟨QL, hFL_eq⟩
    have hQ_rat : ∀ i : ℕ, ∃ a b : Polynomial ℂ, b ≠ 0 ∧
        (QL.coeff i).1.1 = Polynomial.aeval t a * (Polynomial.aeval t b)⁻¹ := by
      intro i; obtain ⟨a, b, hb, hab⟩ := (QL.coeff i).1.2
      exact ⟨a, b, fun h0 => hb (by simp [h0]), hab⟩
    choose aQ bQ hbQ_ne hQ_eq using hQ_rat
    let BQ : Polynomial ℂ := ∏ i ∈ Finset.range (QL.natDegree + 1), bQ i
    have hBQ_ne : BQ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hbQ_ne i
    let HQ_coeff : ℕ → Polynomial ℂ := fun i =>
      if i < QL.natDegree + 1 then
        aQ i * ∏ j ∈ (Finset.range (QL.natDegree + 1)).erase i, bQ j
      else 0
    have hHQ_aeval : ∀ i : ℕ, Polynomial.aeval t (HQ_coeff i) = Polynomial.aeval t BQ * (QL.coeff i).1.1 := by
      intro i
      by_cases hi : i < QL.natDegree + 1
      · dsimp only [HQ_coeff]; rw [if_pos hi]
        have hBQ_split : BQ = bQ i * ∏ j ∈ (Finset.range (QL.natDegree + 1)).erase i, bQ j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)).symm
        have hb_aeval : Polynomial.aeval t (bQ i) ≠ 0 := aeval_ne_zero_of_ne_zero hst _ (hbQ_ne i)
        rw [hQ_eq i, hBQ_split, map_mul, map_mul]
        calc Polynomial.aeval t (aQ i) * Polynomial.aeval t (∏ j ∈ (Finset.range (QL.natDegree + 1)).erase i, bQ j)
            = Polynomial.aeval t (∏ j ∈ (Finset.range (QL.natDegree + 1)).erase i, bQ j) *
                Polynomial.aeval t (aQ i) := aeval_comm t _ _
          _ = Polynomial.aeval t (bQ i) *
                Polynomial.aeval t (∏ j ∈ (Finset.range (QL.natDegree + 1)).erase i, bQ j) *
                (Polynomial.aeval t (aQ i) * (Polynomial.aeval t (bQ i))⁻¹) := by
              rw [aeval_comm t (bQ i), mul_assoc, ← mul_assoc (Polynomial.aeval t (bQ i)),
                aeval_comm t (bQ i), mul_assoc (Polynomial.aeval t (aQ i)),
                mul_inv_cancel₀ hb_aeval, mul_one]
      · dsimp only [HQ_coeff]; rw [if_neg hi, map_zero]
        have hgt : QL.natDegree < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        change 0 = Polynomial.aeval t BQ * 0; rw [mul_zero]
    let HQ : Polynomial (Polynomial ℂ) :=
      ∑ i ∈ Finset.range (QL.natDegree + 1), Polynomial.monomial i (HQ_coeff i)
    have hHQ_coeff : ∀ i : ℕ, HQ.coeff i = HQ_coeff i := by
      intro i
      simp only [HQ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hi : i < QL.natDegree + 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [hbi]
        · intro hn; exact absurd (Finset.mem_range.mpr hi) hn
      · rw [Finset.sum_eq_zero fun b hb => by
          have hbi : b ≠ i := by have := Finset.mem_range.mp hb; omega
          simp [hbi]]
        dsimp only [HQ_coeff]; rw [if_neg hi]
    -- Compare coefficients of C (B * BQ) * F₀ and C q * (H * HQ) via aeval t
    have hmul_eq : Polynomial.C (B * BQ) * F₀ = Polynomial.C q * (H * HQ) := by
      apply Polynomial.ext
      intro i
      apply aeval_injective hst
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_mul]
      have hFi : F₀.coeff i = Polynomial.C (p.coeff i) * q - Polynomial.C (q.coeff i) * p := by
        simp [F₀, Polynomial.coeff_mul_C, Polynomial.coeff_map, mul_comm]
      have hFLi : (FL.coeff i).1.1 = algebraMap ℂ D (p.coeff i) - u * algebraMap ℂ D (q.coeff i) := by
        simp [FL, Polynomial.coeff_map, Polynomial.coeff_C_mul, algCL]
        rfl
      have hFL_prod_i : (FL.coeff i).1.1 =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (M.coeff x.1).1.1 * (QL.coeff x.2).1.1 := by
        have h1 := congrArg (fun r => (r.coeff i).1.1) hFL_eq
        rw [Polynomial.coeff_mul] at h1
        rw [h1]
        have hsum_L : ∀ (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L),
            (∑ x ∈ S, f x).1.1 = ∑ x ∈ S, (f x).1.1 := by
          intro S f
          refine Finset.induction_on S (by rfl) fun a s ha ih => ?_
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg ((f a).1.1 + ·) ih
        exact hsum_L _ _
      have hlhs : Polynomial.aeval t (B * BQ * F₀.coeff i) =
          Polynomial.aeval t q * (Polynomial.aeval t B * Polynomial.aeval t BQ * (FL.coeff i).1.1) := by
        rw [hFi, hFLi, hu_eq, map_mul, map_mul, map_sub, map_mul, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_C]
        have hq_cancel : Polynomial.aeval t q * (algebraMap ℂ D (p.coeff i) -
            Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹ * algebraMap ℂ D (q.coeff i)) =
            algebraMap ℂ D (p.coeff i) * Polynomial.aeval t q -
            algebraMap ℂ D (q.coeff i) * Polynomial.aeval t p := by
          rw [mul_sub, Algebra.commutes, ← mul_assoc, ← mul_assoc, aeval_comm t q p,
            mul_assoc (Polynomial.aeval t p), mul_inv_cancel₀ hq_aeval, mul_one, Algebra.commutes]
        calc Polynomial.aeval t B * Polynomial.aeval t BQ *
              (algebraMap ℂ D (p.coeff i) * Polynomial.aeval t q -
                algebraMap ℂ D (q.coeff i) * Polynomial.aeval t p)
            = Polynomial.aeval t B * Polynomial.aeval t BQ *
                (Polynomial.aeval t q * (algebraMap ℂ D (p.coeff i) -
                  Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹ * algebraMap ℂ D (q.coeff i))) := by
              rw [hq_cancel]
          _ = Polynomial.aeval t q * (Polynomial.aeval t B * Polynomial.aeval t BQ *
                (algebraMap ℂ D (p.coeff i) -
                  Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹ * algebraMap ℂ D (q.coeff i))) := by
              rw [← mul_assoc (Polynomial.aeval t B * Polynomial.aeval t BQ),
                ← map_mul, aeval_comm t (B * BQ) q, map_mul, mul_assoc]
      have hrhs : Polynomial.aeval t (q * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, H.coeff x.1 * HQ.coeff x.2) =
          Polynomial.aeval t q * (Polynomial.aeval t B * Polynomial.aeval t BQ * (FL.coeff i).1.1) := by
        rw [map_mul, map_sum, hFL_prod_i]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, hH_coeff, hHQ_coeff, hH_aeval, hHQ_aeval]
        have hc1 : (M.coeff x.1).1.1 * Polynomial.aeval t BQ =
            Polynomial.aeval t BQ * (M.coeff x.1).1.1 := ratSet_comm (M.coeff x.1).1.2 (ratSet_aeval t BQ)
        calc Polynomial.aeval t B * (M.coeff x.1).1.1 * (Polynomial.aeval t BQ * (QL.coeff x.2).1.1)
            = Polynomial.aeval t B * ((M.coeff x.1).1.1 * Polynomial.aeval t BQ) * (QL.coeff x.2).1.1 := by
              simp only [mul_assoc]
          _ = Polynomial.aeval t B * (Polynomial.aeval t BQ * (M.coeff x.1).1.1) * (QL.coeff x.2).1.1 := by
              rw [hc1]
          _ = Polynomial.aeval t B * Polynomial.aeval t BQ * ((M.coeff x.1).1.1 * (QL.coeff x.2).1.1) := by
              simp only [mul_assoc]
      rw [hlhs, hrhs]
    have hdvd_C : M₀ ∣ Polynomial.C (B * BQ) * F₀ := by
      rw [hmul_eq, hH_eq_cM₀]
      exact ⟨Polynomial.C q * Polynomial.C H.content * HQ, by ring⟩
    exact dvd_of_isPrimitive_of_dvd_C_mul hM₀_prim (mul_ne_zero hB_ne hBQ_ne) hdvd_C
  -- Factor F₀ = M₀ * Q₀ and show Q₀ has degree 0 in both T and X!
  rcases hM₀_dvd_F₀ with ⟨Q₀, hF₀_eq⟩
  have hF₀_ne : F₀ ≠ 0 := by
    intro h0
    have hcoeff_m : F₀.coeff m = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcm : F₀.coeff m = Polynomial.C (p.coeff m) * q - Polynomial.C (q.coeff m) * p := by
      simp [F₀, Polynomial.coeff_mul_C, Polynomial.coeff_map, mul_comm]
    rw [hcm, sub_eq_zero] at hcoeff_m
    by_cases hqm : q.coeff m = 0
    · have hpm : p.coeff m ≠ 0 := by
        have hpd : p.natDegree = m := by
          rcases le_max_iff.mp (le_rfl : m ≤ max p.natDegree q.natDegree) with h1 | h2
          · exact le_antisymm (le_max_left _ _) h1
          · have hqd : q.natDegree = m := le_antisymm (le_max_right _ _) h2
            exfalso; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
              (by rw [Polynomial.leadingCoeff, hqd]; exact hqm)
        rw [← hpd]
        exact Polynomial.leadingCoeff_ne_zero.mpr (fun hp0 => by
          rw [hp0, Polynomial.natDegree_zero] at hpd; omega)
      rw [hqm, map_zero, zero_mul] at hcoeff_m
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hpm) hq_ne hcoeff_m
    · apply hk₀_notC (p.coeff m * (q.coeff m)⁻¹)
      have hp_eq : p = Polynomial.C (p.coeff m * (q.coeff m)⁻¹) * q := by
        have h1 : Polynomial.C (q.coeff m) * (Polynomial.C (p.coeff m * (q.coeff m)⁻¹) * q) =
            Polynomial.C (q.coeff m) * p := by
          rw [← mul_assoc, ← map_mul, mul_comm (q.coeff m), mul_assoc, inv_mul_cancel₀ hqm,
            mul_one, hcoeff_m]
        exact (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hqm) h1).symm
      change u = _
      conv_lhs => rw [hu_eq, hp_eq, map_mul, Polynomial.aeval_C, mul_assoc, mul_inv_cancel₀ hq_aeval, mul_one]
  have hM₀_ne : M₀ ≠ 0 := hM₀_prim.ne_zero
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 => hF₀_ne (by rw [hF₀_eq, h0, mul_zero])
  have hswapM₀_ne : swapPoly M₀ ≠ 0 := fun h0 => hM₀_ne (swapPoly_injective (by simpa using h0))
  have hswapQ₀_ne : swapPoly Q₀ ≠ 0 := fun h0 => hQ₀_ne (swapPoly_injective (by simpa using h0))
  have hswapQ₀_deg0 : (swapPoly Q₀).natDegree = 0 := by
    have hmul_deg : (swapPoly F₀).natDegree = (swapPoly M₀).natDegree + (swapPoly Q₀).natDegree := by
      rw [hF₀_eq, map_mul, Polynomial.natDegree_mul hswapM₀_ne hswapQ₀_ne]
    omega
  let q₀ : Polynomial ℂ := (swapPoly Q₀).coeff 0
  have hQ₀_eq_map : Q₀ = q₀.map Polynomial.C := by
    have h1 : swapPoly Q₀ = Polynomial.C q₀ := Polynomial.eq_C_of_natDegree_eq_zero hswapQ₀_deg0
    have h2 := congrArg swapPoly h1
    rw [swapPoly_involutive, swapPoly_C] at h2
    exact h2
  have hq₀_ne : q₀ ≠ 0 := fun h0 => hQ₀_ne (by rw [hQ₀_eq_map, h0, Polynomial.map_zero])
  have hq₀_deg0 : q₀.natDegree = 0 := by
    by_contra hpos
    have hdeg_ne : q₀.degree ≠ 0 := fun hd =>
      hpos (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd))
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q₀ hdeg_ne
    have heval_mapC : ∀ r : Polynomial ℂ,
        Polynomial.eval (Polynomial.C α) (r.map Polynomial.C) = Polynomial.C (r.eval α) := by
      intro r
      induction r using Polynomial.induction_on' with
      | add a b iha ihb => simp [Polynomial.map_add, Polynomial.eval_add, iha, ihb]
      | monomial k c =>
        simp only [Polynomial.map_monomial, Polynomial.eval_monomial, ← Polynomial.C_pow,
          ← Polynomial.C_mul]
    have hev := congrArg (Polynomial.eval (Polynomial.C α)) hF₀_eq
    have hev_Q₀ : Polynomial.eval (Polynomial.C α) Q₀ = 0 := by
      rw [hQ₀_eq_map, heval_mapC, Polynomial.IsRoot.def.mp hα, map_zero]
    have hev_F₀ : Polynomial.eval (Polynomial.C α) F₀ =
        Polynomial.C (p.eval α) * q - Polynomial.C (q.eval α) * p := by
      dsimp only [F₀]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, heval_mapC, heval_mapC,
        Polynomial.eval_C, Polynomial.eval_C]
    rw [Polynomial.eval_mul, hev_Q₀, mul_zero, hev_F₀, sub_eq_zero] at hev
    by_cases hqα : q.eval α = 0
    · rw [hqα, map_zero, zero_mul] at hev
      have hpα : p.eval α = 0 := by
        rcases mul_eq_zero.mp hev with hc | hq0
        · exact Polynomial.C_eq_zero.mp hc
        · exact absurd hq0 hq_ne
      have hdvd_p : (Polynomial.X - Polynomial.C α) ∣ p := Polynomial.dvd_iff_isRoot.mpr hpα
      have hdvd_q : (Polynomial.X - Polynomial.C α) ∣ q := Polynomial.dvd_iff_isRoot.mpr hqα
      have hunit : IsUnit (Polynomial.X - Polynomial.C α) := hcop.isUnit_of_dvd' hdvd_p hdvd_q
      have hdeg1 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      rw [Polynomial.natDegree_X_sub_C] at hdeg1
      omega
    · apply hk₀_notC (p.eval α * (q.eval α)⁻¹)
      have hp_eq : p = Polynomial.C (p.eval α * (q.eval α)⁻¹) * q := by
        have h1 : Polynomial.C (q.eval α) * (Polynomial.C (p.eval α * (q.eval α)⁻¹) * q) =
            Polynomial.C (q.eval α) * p := by
          rw [← mul_assoc, ← map_mul, mul_comm (q.eval α), mul_assoc, inv_mul_cancel₀ hqα,
            mul_one, hev]
        exact (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hqα) h1).symm
      change u = _
      conv_lhs => rw [hu_eq, hp_eq, map_mul, Polynomial.aeval_C, mul_assoc, mul_inv_cancel₀ hq_aeval, mul_one]
  have hQ₀_deg0 : Q₀.natDegree = 0 := by
    rw [hQ₀_eq_map, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hq₀_deg0]
  have hF₀_deg : F₀.natDegree = m := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      have hcj : F₀.coeff j = Polynomial.C (p.coeff j) * q - Polynomial.C (q.coeff j) * p := by
        simp [F₀, Polynomial.coeff_mul_C, Polynomial.coeff_map, mul_comm]
      rw [hcj, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hj),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hj)]
      simp
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      intro h0
      have hcm : F₀.coeff m = Polynomial.C (p.coeff m) * q - Polynomial.C (q.coeff m) * p := by
        simp [F₀, Polynomial.coeff_mul_C, Polynomial.coeff_map, mul_comm]
      rw [hcm, sub_eq_zero] at h0
      by_cases hqm : q.coeff m = 0
      · have hpm : p.coeff m ≠ 0 := by
          have hpd : p.natDegree = m := by
            rcases le_max_iff.mp (le_rfl : m ≤ max p.natDegree q.natDegree) with h1 | h2
            · exact le_antisymm (le_max_left _ _) h1
            · have hqd : q.natDegree = m := le_antisymm (le_max_right _ _) h2
              exfalso; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
                (by rw [Polynomial.leadingCoeff, hqd]; exact hqm)
          rw [← hpd]
          exact Polynomial.leadingCoeff_ne_zero.mpr (fun hp0 => by
            rw [hp0, Polynomial.natDegree_zero] at hpd; omega)
        rw [hqm, map_zero, zero_mul] at h0
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hpm) hq_ne h0
      · apply hk₀_notC (p.coeff m * (q.coeff m)⁻¹)
        have hp_eq : p = Polynomial.C (p.coeff m * (q.coeff m)⁻¹) * q := by
          have h1 : Polynomial.C (q.coeff m) * (Polynomial.C (p.coeff m * (q.coeff m)⁻¹) * q) =
              Polynomial.C (q.coeff m) * p := by
            rw [← mul_assoc, ← map_mul, mul_comm (q.coeff m), mul_assoc, inv_mul_cancel₀ hqm,
              mul_one, h0]
          exact (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hqm) h1).symm
        change u = _
        conv_lhs => rw [hu_eq, hp_eq, map_mul, Polynomial.aeval_C, mul_assoc, mul_inv_cancel₀ hq_aeval, mul_one]
  have hm_eq_d : m = M.natDegree := by
    rw [← hF₀_deg, hF₀_eq, Polynomial.natDegree_mul hM₀_ne hQ₀_ne, hM₀_deg, hQ₀_deg0, add_zero]
  have hm_le_G : m ≤ Nat.card G := hm_eq_d ▸ hM_le_card
  -- Show ratSet t is spanned over ratSet u by {1, t, ..., t^{m-1}}!
  refine ⟨u, hu_rat, hu_inv, hk₀_notC, m, hm_pos, hm_le_G, ?_⟩
  let Su : Set D := {z : D | ∃ c : Fin m → D, (∀ i, c i ∈ ratSet u) ∧ z = ∑ i : Fin m, t ^ i.val * c i}
  have hSu_zero : (0 : D) ∈ Su := ⟨fun _ => 0, fun _ => ratSet_zero u, by simp⟩
  have hSu_one : (1 : D) ∈ Su := by
    refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => by dsimp only; split_ifs; exact ratSet_one u; exact ratSet_zero u, ?_⟩
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
    · simp
    · intro b _ hb; have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [hb0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hSu_add : ∀ a b : D, a ∈ Su → b ∈ Su → a + b ∈ Su := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨fun i => c₁ i + c₂ i, fun i => ratSet_add (hc₁ i) (hc₂ i), ?_⟩
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hSu_rmul : ∀ a e : D, a ∈ Su → e ∈ ratSet u → a * e ∈ Su := by
    rintro _ e ⟨c₁, hc₁, rfl⟩ he
    refine ⟨fun i => c₁ i * e, fun i => ratSet_mul (hc₁ i) he, ?_⟩
    rw [Finset.sum_mul]; simp_rw [mul_assoc]
  -- Express t^m as a ratSet u linear combination of 1, ..., t^{m-1}
  have htm_mem : t ^ m ∈ Su := by
    let lc : D := algebraMap ℂ D (p.coeff m) - u * algebraMap ℂ D (q.coeff m)
    have hlc_mem : lc ∈ ratSet u :=
      ratSet_sub (ratSet_algebraMap u _) (ratSet_mul (ratSet_x u) (ratSet_algebraMap u _))
    have hlc_ne : lc ≠ 0 := by
      intro h0
      have heq : algebraMap ℂ D (p.coeff m) = u * algebraMap ℂ D (q.coeff m) := sub_eq_zero.mp h0
      by_cases hqm : q.coeff m = 0
      · rw [hqm, map_zero, mul_zero] at heq
        have hpm0 : p.coeff m = 0 := (algebraMap ℂ D).injective (by simpa using heq)
        have hpd : p.natDegree = m := by
          rcases le_max_iff.mp (le_rfl : m ≤ max p.natDegree q.natDegree) with h1 | h2
          · exact le_antisymm (le_max_left _ _) h1
          · have hqd : q.natDegree = m := le_antisymm (le_max_right _ _) h2
            exfalso; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
              (by rw [Polynomial.leadingCoeff, hqd]; exact hqm)
        have hp_ne : p ≠ 0 := fun hp0 => by rw [hp0, Polynomial.natDegree_zero] at hpd; omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
          (by rw [Polynomial.leadingCoeff, hpd]; exact hpm0)
      · apply hk₀_notC (p.coeff m * (q.coeff m)⁻¹)
        have hqm_D : algebraMap ℂ D (q.coeff m) ≠ 0 := by
          simpa using (algebraMap ℂ D).injective.ne hqm
        change u = _
        rw [map_mul, map_inv₀, heq, mul_assoc, mul_inv_cancel₀ hqm_D, mul_one]
    have hrel0 : Polynomial.aeval t p - u * Polynomial.aeval t q = 0 := by
      rw [hu_eq, mul_assoc, inv_mul_cancel₀ hq_aeval, mul_one, sub_self]
    have hp_sum : Polynomial.aeval t p = ∑ k ∈ Finset.range (m + 1), algebraMap ℂ D (p.coeff k) * t ^ k := by
      rw [Polynomial.aeval_eq_sum_range' (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self m))]
      refine Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]
    have hq_sum : Polynomial.aeval t q = ∑ k ∈ Finset.range (m + 1), algebraMap ℂ D (q.coeff k) * t ^ k := by
      rw [Polynomial.aeval_eq_sum_range' (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self m))]
      refine Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]
    rw [hp_sum, hq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ] at hrel0
    have hcomm_u : ∀ k : ℕ, algebraMap ℂ D (p.coeff k) * t ^ k - u * (algebraMap ℂ D (q.coeff k) * t ^ k) =
        t ^ k * (algebraMap ℂ D (p.coeff k) - u * algebraMap ℂ D (q.coeff k)) := by
      intro k
      have h1 : algebraMap ℂ D (p.coeff k) * t ^ k = t ^ k * algebraMap ℂ D (p.coeff k) :=
        Algebra.commutes _ _
      have h2 : u * (algebraMap ℂ D (q.coeff k) * t ^ k) =
          t ^ k * (u * algebraMap ℂ D (q.coeff k)) := by
        rw [← mul_assoc, ratSet_comm (ratSet_mul hu_rat (ratSet_algebraMap t _)) (ratSet_pow (ratSet_x t) k)]
      rw [h1, h2, mul_sub]
    simp_rw [hcomm_u] at hrel0
    have htm_lc : t ^ m * lc = -(∑ k ∈ Finset.range m,
        t ^ k * (algebraMap ℂ D (p.coeff k) - u * algebraMap ℂ D (q.coeff k))) :=
      eq_neg_of_add_eq_zero_right hrel0
    refine ⟨fun i => -((algebraMap ℂ D (p.coeff i.val) - u * algebraMap ℂ D (q.coeff i.val)) * lc⁻¹),
      fun i => ratSet_neg (ratSet_mul (ratSet_sub (ratSet_algebraMap u _)
        (ratSet_mul (ratSet_x u) (ratSet_algebraMap u _))) (ratSet_inv hlc_mem)), ?_⟩
    calc t ^ m = t ^ m * lc * lc⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hlc_ne, mul_one]
      _ = -(∑ k ∈ Finset.range m,
            t ^ k * (algebraMap ℂ D (p.coeff k) - u * algebraMap ℂ D (q.coeff k))) * lc⁻¹ := by rw [htm_lc]
      _ = ∑ i : Fin m, t ^ i.val * -((algebraMap ℂ D (p.coeff i.val) -
            u * algebraMap ℂ D (q.coeff i.val)) * lc⁻¹) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => by simp only [neg_mul, mul_neg, mul_assoc]
  have hSu_t_mul : ∀ z ∈ Su, t * z ∈ Su := by
    rintro _ ⟨c, hc, rfl⟩
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin m, t * (t ^ i.val * c i) ∈ Su := by
      intro i
      rw [← mul_assoc, ← pow_succ']
      by_cases hlt : i.val + 1 < m
      · refine ⟨fun j => if j.val = i.val + 1 then c i else 0,
          fun j => by dsimp only; split_ifs; exact hc i; exact ratSet_zero u, ?_⟩
        rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin m)]
        · simp
        · intro j _ hj; have : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h); simp [this]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · have heq : i.val + 1 = m := by omega
        rw [heq]
        exact hSu_rmul _ _ htm_mem (hc i)
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) hSu_zero fun i s hi ih => ?_
    rw [Finset.sum_insert hi]
    exact hSu_add _ _ (hterm i) ih
  have hSu_aeval : ∀ r : Polynomial ℂ, Polynomial.aeval t r ∈ Su := by
    intro r
    induction r using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add]; exact hSu_add _ _ iha ihb
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      have hpow : t ^ k ∈ Su := by
        induction k with
        | zero => simpa using hSu_one
        | succ k ih => rw [pow_succ']; exact hSu_t_mul _ ih
      rw [Algebra.commutes]
      exact hSu_rmul _ _ hpow (ratSet_algebraMap u c)
  have hSu_mul : ∀ a b : D, a ∈ Su → b ∈ Su → a * b ∈ Su := by
    rintro _ b ⟨c, hc, rfl⟩ hb
    rw [Finset.sum_mul]
    have hpow_mul : ∀ k : ℕ, ∀ z ∈ Su, t ^ k * z ∈ Su := by
      intro k
      induction k with
      | zero => intro z hz; simpa using hz
      | succ k ih => intro z hz; rw [pow_succ', mul_assoc]; exact hSu_t_mul _ (ih z hz)
    have hrat_mul : ∀ e ∈ ratSet u, ∀ z ∈ Su, e * z ∈ Su := by
      rintro e he _ ⟨d, hd, rfl⟩
      rw [Finset.mul_sum]
      refine ⟨fun i => e * d i, fun i => ratSet_mul he (hd i), ?_⟩
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : e * t ^ i.val = t ^ i.val * e := by
        have he_t : e ∈ ratSet t := by
          obtain ⟨p₁, q₁, hq₁, rfl⟩ := he
          have hpow : ∀ r : Polynomial ℂ, Polynomial.aeval u r ∈ ratSet t := by
            intro r
            induction r using Polynomial.induction_on' with
            | add a b iha ihb => rw [map_add]; exact ratSet_add iha ihb
            | monomial k c =>
              rw [Polynomial.aeval_monomial]
              exact ratSet_mul (ratSet_algebraMap t c) (ratSet_pow hu_rat k)
          exact ratSet_mul (hpow p₁) (ratSet_inv (hpow q₁))
        exact ratSet_comm he_t (ratSet_pow (ratSet_x t) i.val)
      rw [← mul_assoc, hcomm, mul_assoc]
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) hSu_zero fun i s hi ih => ?_
    rw [Finset.sum_insert hi]
    exact hSu_add _ _ (by rw [mul_assoc]; exact hpow_mul i.val _ (hrat_mul (c i) (hc i) b hb)) ih
  intro z hz
  obtain ⟨pz, qz, hqz, rfl⟩ := hz
  have hpz : Polynomial.aeval t pz ∈ Su := hSu_aeval pz
  have hqz_mem : Polynomial.aeval t qz ∈ Su := hSu_aeval qz
  have hqz_inv : (Polynomial.aeval t qz)⁻¹ ∈ Su :=
    inv_mem_of_finite_right_span (ratSubalgebra u) (fun _ h => ratSet_inv h)
      (fun i : Fin m => t ^ i.val) Su rfl hqz hSu_one (fun w hw => hSu_mul _ _ hqz_mem hw)
  exact hSu_mul _ _ hpz hqz_inv

/- ### Section 4: Averaged invariant `v ∈ D^G` and right-spanning `D` over `E` -/

theorem main_H2 : OMA.R_mo_458772_R1_H3_R1.H2 := by
  intro D _ _ G _ hG_hyp
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨t, s, hst, hfrac, hG_t⟩ := hG_hyp
  -- Step 1: Lüroth generator u ∈ ratSet t^G \ ℂ with degree m ≤ |G|
  obtain ⟨u, hu_rat, hu_inv, hu_notC, m, hm_pos, hm_le_G, hrat_span⟩ :=
    exists_luroth_generator G hst hG_t
  -- Step 2: Construct w := s * u'⁻¹ and average over G to get v ∈ D^G
  set u' : D := s * u - u * s
  have hu'_rat : u' ∈ ratSet t := ratSet_deriv hst hu_rat
  have hu'_ne : u' ≠ 0 := ratSet_deriv_ne_zero hst hu_rat hu_notC
  set w : D := s * u'⁻¹
  have hwu : w * u - u * w = 1 := by
    have hcomm : u'⁻¹ * u = u * u'⁻¹ := ratSet_comm (ratSet_inv hu'_rat) hu_rat
    calc w * u - u * w
        = s * (u'⁻¹ * u) - u * s * u'⁻¹ := by simp only [w, mul_assoc]
      _ = s * (u * u'⁻¹) - u * s * u'⁻¹ := by rw [hcomm]
      _ = (s * u - u * s) * u'⁻¹ := by rw [sub_mul, mul_assoc s]
      _ = u' * u'⁻¹ := rfl
      _ = 1 := mul_inv_cancel₀ hu'_ne
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hG_ne : ((Nat.card G : ℂ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hG_pos)
  set v : D := ((Nat.card G : ℂ)⁻¹ : ℂ) • ∑ g : G, (g : D ≃ₐ[ℂ] D) w
  have hv_inv : ∀ h : G, (h : D ≃ₐ[ℂ] D) v = v := by
    intro h
    dsimp only [v]
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    rfl
  have hvu : v * u - u * v = 1 := by
    have hgw : ∀ g : G, (g : D ≃ₐ[ℂ] D) w * u - u * (g : D ≃ₐ[ℂ] D) w = 1 := by
      intro g
      calc (g : D ≃ₐ[ℂ] D) w * u - u * (g : D ≃ₐ[ℂ] D) w
          = (g : D ≃ₐ[ℂ] D) w * (g : D ≃ₐ[ℂ] D) u - (g : D ≃ₐ[ℂ] D) u * (g : D ≃ₐ[ℂ] D) w := by
            rw [hu_inv g]
        _ = (g : D ≃ₐ[ℂ] D) (w * u - u * w) := by simp only [map_sub, map_mul]
        _ = 1 := by rw [hwu, map_one]
    have hsum : (∑ g : G, (g : D ≃ₐ[ℂ] D) w) * u - u * (∑ g : G, (g : D ≃ₐ[ℂ] D) w) =
        algebraMap ℂ D (Nat.card G : ℂ) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [hgw]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
        map_natCast]
    dsimp only [v]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hsum, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hG_ne, map_one]
  -- Step 3: Show v - w ∈ ratSet t using centralizer_x_eq_ratSet
  have hG_rat : ∀ (g : G) {z : D}, z ∈ ratSet t → (g : D ≃ₐ[ℂ] D) z ∈ ratSet t := by
    intro g z hz
    obtain ⟨p, q, hq, rfl⟩ := hz
    have hpow : ∀ r : Polynomial ℂ, (g : D ≃ₐ[ℂ] D) (Polynomial.aeval t r) ∈ ratSet t := by
      intro r
      induction r using Polynomial.induction_on' with
      | add a b iha ihb => simp only [map_add]; exact ratSet_add iha ihb
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, map_mul, AlgEquiv.commutes, map_pow]
        exact ratSet_mul (ratSet_algebraMap t c) (ratSet_pow (hG_t g) k)
    rw [map_mul, map_inv₀]
    exact ratSet_mul (hpow p) (ratSet_inv (hpow q))
  have hgw_sub : ∀ g : G, (g : D ≃ₐ[ℂ] D) w - w ∈ ratSet t := by
    intro g
    have hgt_notC : ∀ c : ℂ, (g : D ≃ₐ[ℂ] D) t ≠ algebraMap ℂ D c := by
      intro c hgc
      have ht_eq : t = algebraMap ℂ D c := by
        have := congrArg (g : D ≃ₐ[ℂ] D).symm hgc
        simpa using this
      exact aeval_ne_zero_of_ne_zero hst (Polynomial.X - Polynomial.C c)
        (Polynomial.X_sub_C_ne_zero c) (by simp [ht_eq])
    set δg : D := s * (g : D ≃ₐ[ℂ] D) t - (g : D ≃ₐ[ℂ] D) t * s
    have hδg_rat : δg ∈ ratSet t := ratSet_deriv hst (hG_t g)
    have hδg_ne : δg ≠ 0 := ratSet_deriv_ne_zero hst (hG_t g) hgt_notC
    set zg : D := (g : D ≃ₐ[ℂ] D) s - s * δg⁻¹
    have hzg_comm : zg * (g : D ≃ₐ[ℂ] D) t = (g : D ≃ₐ[ℂ] D) t * zg := by
      have h1 : (g : D ≃ₐ[ℂ] D) s * (g : D ≃ₐ[ℂ] D) t - (g : D ≃ₐ[ℂ] D) t * (g : D ≃ₐ[ℂ] D) s = 1 := by
        rw [← map_mul, ← map_mul, ← map_sub, hst, map_one]
      have h2 : (s * δg⁻¹) * (g : D ≃ₐ[ℂ] D) t - (g : D ≃ₐ[ℂ] D) t * (s * δg⁻¹) = 1 := by
        have hcomm : δg⁻¹ * (g : D ≃ₐ[ℂ] D) t = (g : D ≃ₐ[ℂ] D) t * δg⁻¹ :=
          ratSet_comm (ratSet_inv hδg_rat) (hG_t g)
        calc s * δg⁻¹ * (g : D ≃ₐ[ℂ] D) t - (g : D ≃ₐ[ℂ] D) t * (s * δg⁻¹)
            = s * (δg⁻¹ * (g : D ≃ₐ[ℂ] D) t) - (g : D ≃ₐ[ℂ] D) t * s * δg⁻¹ := by simp only [mul_assoc]
          _ = s * ((g : D ≃ₐ[ℂ] D) t * δg⁻¹) - (g : D ≃ₐ[ℂ] D) t * s * δg⁻¹ := by rw [hcomm]
          _ = (s * (g : D ≃ₐ[ℂ] D) t - (g : D ≃ₐ[ℂ] D) t * s) * δg⁻¹ := by rw [sub_mul, mul_assoc s]
          _ = 1 := mul_inv_cancel₀ hδg_ne
      apply sub_eq_zero.mp
      calc zg * (g : D ≃ₐ[ℂ] D) t - (g : D ≃ₐ[ℂ] D) t * zg
          = ((g : D ≃ₐ[ℂ] D) s * (g : D ≃ₐ[ℂ] D) t - (g : D ≃ₐ[ℂ] D) t * (g : D ≃ₐ[ℂ] D) s) -
            ((s * δg⁻¹) * (g : D ≃ₐ[ℂ] D) t - (g : D ≃ₐ[ℂ] D) t * (s * δg⁻¹)) := by
              dsimp only [zg]; rw [sub_mul, mul_sub]; abel
        _ = 1 - 1 := by rw [h1, h2]
        _ = 0 := sub_self 1
    have hginv_comm : (g⁻¹ : G).1 zg * t = t * (g⁻¹ : G).1 zg := by
      have h1 := congrArg (g⁻¹ : G).1 hzg_comm
      have hgt : (g⁻¹ : G).1 ((g : D ≃ₐ[ℂ] D) t) = t := by
        change ((g⁻¹ * g : G) : D ≃ₐ[ℂ] D) t = t
        rw [inv_mul_cancel]; rfl
      simpa only [map_mul, hgt] using h1
    have hginv_rat : (g⁻¹ : G).1 zg ∈ ratSet t :=
      OMA.R_mo_458772_R1_H3_R1.centralizer_x_eq_ratSet hst hfrac hginv_comm
    have hzg_rat : zg ∈ ratSet t := by
      have h1 := hG_rat g hginv_rat
      have hgg : (g : D ≃ₐ[ℂ] D) ((g⁻¹ : G).1 zg) = zg := by
        change ((g * g⁻¹ : G) : D ≃ₐ[ℂ] D) zg = zg
        rw [mul_inv_cancel]; rfl
      rwa [hgg] at h1
    have hgs_eq : (g : D ≃ₐ[ℂ] D) s = s * δg⁻¹ + zg := by dsimp only [zg]; abel
    set α : D := δg⁻¹ * (g : D ≃ₐ[ℂ] D) (u'⁻¹)
    set β : D := zg * (g : D ≃ₐ[ℂ] D) (u'⁻¹)
    have hα_rat : α ∈ ratSet t := ratSet_mul (ratSet_inv hδg_rat) (hG_rat g (ratSet_inv hu'_rat))
    have hβ_rat : β ∈ ratSet t := ratSet_mul hzg_rat (hG_rat g (ratSet_inv hu'_rat))
    have hgw_eq : (g : D ≃ₐ[ℂ] D) w = s * α + β := by
      dsimp only [w, α, β]
      rw [map_mul, hgs_eq, add_mul, mul_assoc]
    have hgw_u : (g : D ≃ₐ[ℂ] D) w * u - u * (g : D ≃ₐ[ℂ] D) w = 1 := by
      calc (g : D ≃ₐ[ℂ] D) w * u - u * (g : D ≃ₐ[ℂ] D) w
          = (g : D ≃ₐ[ℂ] D) w * (g : D ≃ₐ[ℂ] D) u - (g : D ≃ₐ[ℂ] D) u * (g : D ≃ₐ[ℂ] D) w := by
            rw [hu_inv g]
        _ = (g : D ≃ₐ[ℂ] D) (w * u - u * w) := by simp only [map_sub, map_mul]
        _ = 1 := by rw [hwu, map_one]
    have hα_eq : u' * α = 1 := by
      have h1 : (s * α + β) * u - u * (s * α + β) = u' * α := by
        rw [add_mul, mul_add, ratSet_comm hβ_rat hu_rat, mul_assoc s α u, ratSet_comm hα_rat hu_rat]
        dsimp only [u']; rw [sub_mul]; simp only [mul_assoc]; abel
      rw [← h1, ← hgw_eq, hgw_u]
    have hα_inv : α = u'⁻¹ := by
      calc α = u'⁻¹ * (u' * α) := by rw [← mul_assoc, inv_mul_cancel₀ hu'_ne, one_mul]
        _ = u'⁻¹ := by rw [hα_eq, mul_one]
    have hsub_eq : (g : D ≃ₐ[ℂ] D) w - w = β := by
      rw [hgw_eq, hα_inv]; dsimp only [w]; abel
    rw [hsub_eq]; exact hβ_rat
  set c₀ : D := v - w
  have hc₀_rat : c₀ ∈ ratSet t := by
    have havg : v - w = ((Nat.card G : ℂ)⁻¹ : ℂ) • ∑ g : G, ((g : D ≃ₐ[ℂ] D) w - w) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, smul_sub]
      congr 1
      rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℂ D), ← map_mul,
        inv_mul_cancel₀ hG_ne, map_one, one_mul]
    rw [show c₀ = v - w from rfl, havg]
    exact ratSet_smul _ (ratSet_sum Finset.univ _ fun g _ => hgw_sub g)
  -- Step 4: Define E := weylDivSubalgebra hvu and verify all 4 properties of H2!
  let E : Subalgebra ℂ D := weylDivSubalgebra hvu
  have hE_inv : ∀ z ∈ E, z⁻¹ ∈ E := fun _ hz => weylDivSubalgebra_inv_mem hvu hz
  have hE_fix : ∀ z ∈ E, ∀ g : G, (g : D ≃ₐ[ℂ] D) z = z := by
    rintro _ ⟨a, ha, b, hb, _, rfl⟩ g
    have hadj : ∀ x ∈ Algebra.adjoin ℂ ({u, v} : Set D), (g : D ≃ₐ[ℂ] D) x = x := by
      intro x hx
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact hu_inv g
        · rw [Set.mem_singleton_iff.mp hy]; exact hv_inv g
      · intro c; exact AlgEquiv.commutes (g : D ≃ₐ[ℂ] D) c
      · intro x y _ _ hx hy; rw [map_add, hx, hy]
      · intro x y _ _ hx hy; rw [map_mul, hx, hy]
    rw [map_mul, map_inv₀, hadj a ha, hadj b hb]
  have huE : u ∈ E := ⟨u, Algebra.subset_adjoin (Set.mem_insert u {v}),
    1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  have hvE : v ∈ E := ⟨v, Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v)),
    1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  have hratu_sub_E : ∀ z ∈ ratSet u, z ∈ E := by
    rintro _ ⟨p, q, hq, rfl⟩
    have haeval_E : ∀ r : Polynomial ℂ, Polynomial.aeval u r ∈ E := by
      intro r
      induction r using Polynomial.induction_on' with
      | add a b iha ihb => rw [map_add]; exact E.add_mem iha ihb
      | monomial k c =>
        rw [Polynomial.aeval_monomial]
        exact E.mul_mem (E.algebraMap_mem c) (E.pow_mem huE k)
    exact E.mul_mem (haeval_E p) (hE_inv _ (haeval_E q))
  -- Step 5: Show M = rightSpan E {1, t, ..., t^{m-1}} equals D!
  let M : Set D := {z : D | ∃ c : Fin m → D, (∀ i, c i ∈ E) ∧ z = ∑ i : Fin m, t ^ i.val * c i}
  have hM_zero : (0 : D) ∈ M := ⟨fun _ => 0, fun _ => E.zero_mem, by simp⟩
  have hM_one : (1 : D) ∈ M := by
    refine ⟨fun i => if i.val = 0 then 1 else 0,
      fun i => by dsimp only; split_ifs; exact E.one_mem; exact E.zero_mem, ?_⟩
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
    · simp
    · intro b _ hb; have : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [this]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hM_add : ∀ a b : D, a ∈ M → b ∈ M → a + b ∈ M := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨fun i => c₁ i + c₂ i, fun i => E.add_mem (hc₁ i) (hc₂ i), ?_⟩
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hM_neg : ∀ a : D, a ∈ M → -a ∈ M := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨fun i => -c i, fun i => E.neg_mem (hc i), ?_⟩
    rw [← Finset.sum_neg_distrib]; simp_rw [mul_neg]
  have hM_sub : ∀ a b : D, a ∈ M → b ∈ M → a - b ∈ M := by
    intro a b ha hb; rw [sub_eq_add_neg]; exact hM_add a (-b) ha (hM_neg b hb)
  have hM_rmul : ∀ a e : D, a ∈ M → e ∈ E → a * e ∈ M := by
    rintro _ e ⟨c, hc, rfl⟩ he
    refine ⟨fun i => c i * e, fun i => E.mul_mem (hc i) he, ?_⟩
    rw [Finset.sum_mul]; simp_rw [mul_assoc]
  have hrat_sub_M : ∀ z ∈ ratSet t, z ∈ M := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := hrat_span z hz
    exact ⟨c, fun i => hratu_sub_E _ (hc i), rfl⟩
  have hM_rat_mul : ∀ k ∈ ratSet t, ∀ z ∈ M, k * z ∈ M := by
    rintro k hk _ ⟨c, hc, rfl⟩
    rw [Finset.mul_sum]
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) hM_zero fun i S hi ih => ?_
    rw [Finset.sum_insert hi]
    exact hM_add _ _ (by
      rw [← mul_assoc]
      exact hM_rmul _ _ (hrat_sub_M _ (ratSet_mul hk (ratSet_pow (ratSet_x t) i.val))) (hc i)) ih
  have hM_v_mul : ∀ z ∈ M, v * z ∈ M := by
    rintro _ ⟨c, hc, rfl⟩
    rw [Finset.mul_sum]
    have hvt : ∀ i : Fin m, v * t ^ i.val ∈ M := by
      intro i
      have hcomm_v : v * t ^ i.val - t ^ i.val * v ∈ ratSet t := by
        have hv_eq : v = s * u'⁻¹ + c₀ := by dsimp only [c₀, w]; abel
        have h1 : v * t ^ i.val - t ^ i.val * v =
            (s * t ^ i.val - t ^ i.val * s) * u'⁻¹ := by
          rw [hv_eq, add_mul, mul_add, ratSet_comm hc₀_rat (ratSet_pow (ratSet_x t) i.val),
            mul_assoc s, ratSet_comm (ratSet_inv hu'_rat) (ratSet_pow (ratSet_x t) i.val),
            sub_mul]
          simp only [mul_assoc]; abel
        rw [h1]
        exact ratSet_mul (ratSet_deriv hst (ratSet_pow (ratSet_x t) i.val)) (ratSet_inv hu'_rat)
      have hsplit : v * t ^ i.val = t ^ i.val * v + (v * t ^ i.val - t ^ i.val * v) := by abel
      rw [hsplit]
      refine hM_add _ _ ?_ (hrat_sub_M _ hcomm_v)
      refine ⟨fun j => if j = i then v else 0,
        fun j => by dsimp only; split_ifs; exact hvE; exact E.zero_mem, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) hM_zero fun i S hi ih => ?_
    rw [Finset.sum_insert hi]
    exact hM_add _ _ (by rw [← mul_assoc]; exact hM_rmul _ _ (hvt i) (hc i)) ih
  have hM_s_mul : ∀ z ∈ M, s * z ∈ M := by
    intro z hz
    have hs_eq : s = v * u' - c₀ * u' := by
      have : v - c₀ = s * u'⁻¹ := by dsimp only [c₀, w]; abel
      rw [← sub_mul, this, mul_assoc, inv_mul_cancel₀ hu'_ne, mul_one]
    rw [hs_eq, sub_mul, mul_assoc, mul_assoc]
    exact hM_sub _ _ (hM_v_mul _ (hM_rat_mul u' hu'_rat z hz))
      (hM_rat_mul c₀ hc₀_rat _ (hM_rat_mul u' hu'_rat z hz))
  have hM_adjoin_mul : ∀ a ∈ Algebra.adjoin ℂ ({t, s} : Set D), ∀ z ∈ M, a * z ∈ M := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro y hy z hz
      rcases Set.mem_insert_iff.mp hy with hyt | hy
      · rw [hyt]; exact hM_rat_mul t (ratSet_x t) z hz
      · rw [Set.mem_singleton_iff.mp hy]; exact hM_s_mul z hz
    · intro c z hz; exact hM_rat_mul _ (ratSet_algebraMap t c) z hz
    · intro a b _ _ ha hb z hz; rw [add_mul]; exact hM_add _ _ (ha z hz) (hb z hz)
    · intro a b _ _ ha hb z hz; rw [mul_assoc]; exact ha _ (hb z hz)
  have hM_all : ∀ z : D, z ∈ M := by
    intro z
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac z
    have hbinv : b⁻¹ ∈ M :=
      inv_mem_of_finite_right_span E hE_inv (fun i : Fin m => t ^ i.val) M rfl hb0 hM_one
        (hM_adjoin_mul b hb)
    exact hM_adjoin_mul a ha _ hbinv
  -- Build the spanning Finset S_fin := {1, t, ..., t^{m-1}}
  let S_fin : Finset D := (Finset.univ : Finset (Fin m)).image (fun i : Fin m => t ^ i.val)
  have ht_inj : Function.Injective (fun i : Fin m => t ^ i.val) := by
    intro i j hij
    by_contra hne
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have hp_ne : (Polynomial.X ^ i.val - Polynomial.X ^ j.val : Polynomial ℂ) ≠ 0 := by
      intro h0
      have := congrArg (fun r : Polynomial ℂ => r.coeff i.val) h0
      simp [hne_val] at this
    exact aeval_ne_zero_of_ne_zero hst _ hp_ne (by simp [hij])
  refine ⟨E, hE_inv, hE_fix, ⟨u, v, huE, hvE, hvu, fun _ hz => hz⟩, S_fin, ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simpa using hm_le_G)
  · intro z
    obtain ⟨c, hcE, hz_eq⟩ := hM_all z
    refine ⟨fun x => if h : ∃ i : Fin m, t ^ i.val = x then c h.choose else 0, ?_, ?_⟩
    · intro x _
      dsimp only
      split_ifs with h
      · exact hcE h.choose
      · exact E.zero_mem
    · rw [hz_eq, Finset.sum_image (fun i _ j _ hij => ht_inj hij)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hex : ∃ j : Fin m, t ^ j.val = t ^ i.val := ⟨i, rfl⟩
      dsimp only
      rw [dif_pos hex, ht_inj hex.choose_spec]

end OMA_mo_458772_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_458772_R1_H3_R1.H2 :=
  OMA_mo_458772_R1_H3_R1_H2.main_H2
