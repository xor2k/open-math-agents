import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1

-- Step mo-365710.R1.H3.R1.H4.R1.H2: hypothesis H2 of reduction mo-365710.R1.H3.R1.H4.R1
-- Credit: @ordinarybob
-- Explicit even-subalgebra Weyl homomorphism and cyclic quadratic extension relations in DM.

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H2

open OMA.S_mo_365710

private lemma comm_inv {D : Type} [DivisionRing D] {a b : D} (h : a * b = b * a) :
    a * b⁻¹ = b⁻¹ * a := by
  by_cases hb : b = 0
  · subst hb; simp
  · apply mul_left_cancel₀ hb
    rw [← mul_assoc, ← h, mul_assoc, mul_inv_cancel₀ hb, mul_one,
        ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private lemma comm_two_inv {D : Type} [DivisionRing D] [CharZero D] (x : D) :
    (2 : D)⁻¹ * x = x * (2 : D)⁻¹ :=
  (comm_inv (show x * (2 : D) = (2 : D) * x by noncomm_ring)).symm

private lemma comm_sub {R : Type*} [Ring R] {z a b : R}
    (ha : z * a = a * z) (hb : z * b = b * z) : z * (a - b) = (a - b) * z := by
  rw [mul_sub, sub_mul, ha, hb]

private lemma comm_add {R : Type*} [Ring R] {z a b : R}
    (ha : z * a = a * z) (hb : z * b = b * z) : z * (a + b) = (a + b) * z := by
  rw [mul_add, add_mul, ha, hb]

private lemma comm_mul {R : Type*} [Ring R] {z a b : R}
    (ha : z * a = a * z) (hb : z * b = b * z) : z * (a * b) = (a * b) * z := by
  rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

private lemma comm_neg {R : Type*} [Ring R] {z a : R}
    (ha : z * a = a * z) : z * (-a) = (-a) * z := by
  rw [mul_neg, neg_mul, ha]

private lemma comm_ofNat {R : Type*} [Ring R] (z : R) (n : ℕ) :
    z * (n : R) = (n : R) * z :=
  (Nat.cast_commute n z).symm.eq

private lemma evalCZ_hom {K DM : Type} [Field K] [DivisionRing DM] [Algebra K DM]
    (C Z : DM) (hCZ : C * Z = Z * C) :
    ∃ f : MvPolynomial (Fin 2) K →+* DM,
      (∀ p, f p = ∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1)) ∧
      (∀ k : K, f (MvPolynomial.C k) = algebraMap K DM k) ∧
      f (MvPolynomial.X 0) = C ∧ f (MvPolynomial.X 1) = Z := by
  let g : MvPolynomial (Fin 2) K → DM :=
    fun p => ∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1)
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_subset : ∀ (p : MvPolynomial (Fin 2) K) (s : Finset (Fin 2 →₀ ℕ)),
      p.support ⊆ s →
      g p = ∑ d ∈ s, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1) := by
    intro p s hs
    refine Finset.sum_subset hs fun d _ hd => ?_
    rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul, zero_mul]
  have hg_add : ∀ p q, g (p + q) = g p + g q := by
    intro p q
    classical
    let s := p.support ∪ q.support
    rw [hg_subset (p + q) s MvPolynomial.support_add,
        hg_subset p s Finset.subset_union_left,
        hg_subset q s Finset.subset_union_right,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_add, map_add, add_mul, add_mul]
  have hg_mon : ∀ d k, g (MvPolynomial.monomial d k) = algebraMap K DM k * C ^ (d 0) * Z ^ (d 1) := by
    intro d k
    rw [hg_subset (MvPolynomial.monomial d k) {d} MvPolynomial.support_monomial_subset,
        Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]
  have hg_C : ∀ k : K, g (MvPolynomial.C k) = algebraMap K DM k := by
    intro k
    rw [MvPolynomial.C_apply, hg_mon]
    simp
  have hg_one : g 1 = 1 := by
    simpa only [map_one] using hg_C 1
  have hg_X0 : g (MvPolynomial.X 0) = C := by
    rw [MvPolynomial.X, hg_mon]
    simp
  have hg_X1 : g (MvPolynomial.X 1) = Z := by
    rw [MvPolynomial.X, hg_mon]
    simp
  have hg_mul : ∀ p q, g (p * q) = g p * g q := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial d1 k1 =>
      intro q
      induction q using MvPolynomial.induction_on' with
      | monomial d2 k2 =>
        rw [MvPolynomial.monomial_mul, hg_mon, hg_mon, hg_mon, Finsupp.add_apply, Finsupp.add_apply,
            map_mul, pow_add, pow_add]
        have hc1 : C ^ d1 0 * algebraMap K DM k2 = algebraMap K DM k2 * C ^ d1 0 :=
          (Algebra.commutes k2 (C ^ d1 0)).symm
        have hc2 : Z ^ d1 1 * algebraMap K DM k2 = algebraMap K DM k2 * Z ^ d1 1 :=
          (Algebra.commutes k2 (Z ^ d1 1)).symm
        have hc3 : Z ^ d1 1 * C ^ d2 0 = C ^ d2 0 * Z ^ d1 1 :=
          ((Commute.symm (show Commute C Z from hCZ)).pow_left (d1 1)).pow_right (d2 0)
        calc
          algebraMap K DM k1 * algebraMap K DM k2 * (C ^ d1 0 * C ^ d2 0) * (Z ^ d1 1 * Z ^ d2 1)
              = algebraMap K DM k1 * (algebraMap K DM k2 * C ^ d1 0) * C ^ d2 0 * Z ^ d1 1 * Z ^ d2 1 := by
                simp only [mul_assoc]
          _ = algebraMap K DM k1 * (C ^ d1 0 * algebraMap K DM k2) * C ^ d2 0 * Z ^ d1 1 * Z ^ d2 1 := by
                rw [hc1]
          _ = algebraMap K DM k1 * C ^ d1 0 * algebraMap K DM k2 * (C ^ d2 0 * Z ^ d1 1) * Z ^ d2 1 := by
                simp only [mul_assoc]
          _ = algebraMap K DM k1 * C ^ d1 0 * algebraMap K DM k2 * (Z ^ d1 1 * C ^ d2 0) * Z ^ d2 1 := by
                rw [hc3]
          _ = algebraMap K DM k1 * C ^ d1 0 * (algebraMap K DM k2 * Z ^ d1 1) * C ^ d2 0 * Z ^ d2 1 := by
                simp only [mul_assoc]
          _ = algebraMap K DM k1 * C ^ d1 0 * (Z ^ d1 1 * algebraMap K DM k2) * C ^ d2 0 * Z ^ d2 1 := by
                rw [hc2]
          _ = algebraMap K DM k1 * C ^ d1 0 * Z ^ d1 1 * (algebraMap K DM k2 * C ^ d2 0 * Z ^ d2 1) := by
                simp only [mul_assoc]
      | add q1 q2 ih1 ih2 =>
        rw [mul_add, hg_add, ih1, ih2, hg_add, mul_add]
    | add p1 p2 ih1 ih2 =>
      intro q
      rw [add_mul, hg_add, ih1 q, ih2 q, hg_add, add_mul]
  exact ⟨{ toFun := g, map_one' := hg_one, map_mul' := hg_mul,
           map_zero' := hg_zero, map_add' := hg_add },
         fun _ => rfl, hg_C, hg_X0, hg_X1⟩

private lemma comm_evalCZ {K DM : Type} [Field K] [DivisionRing DM] [Algebra K DM]
    {C Z x : DM} (hCx : C * x = x * C) (hZx : Z * x = x * Z)
    (p : MvPolynomial (Fin 2) K) :
    (∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1)) * x =
      x * (∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1)) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : algebraMap K DM (MvPolynomial.coeff d p) * x = x * algebraMap K DM (MvPolynomial.coeff d p) :=
    Algebra.commutes _ x
  have h2 : C ^ (d 0) * x = x * C ^ (d 0) := (Commute.pow_left hCx (d 0)).eq
  have h3 : Z ^ (d 1) * x = x * Z ^ (d 1) := (Commute.pow_left hZx (d 1)).eq
  exact (comm_mul (comm_mul h1.symm h2.symm) h3.symm).symm

private lemma lift_frac_hom {K DM : Type} [Field K] [DivisionRing DM] [Algebra K DM]
    (C Z : DM) (hCZ : C * Z = Z * C)
    (hCZ_ind : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 →
      ∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1) ≠ 0) :
    let L := FractionRing (MvPolynomial (Fin 2) K)
    let pL := algebraMap (MvPolynomial (Fin 2) K) L
    ∃ φL : L →+* DM,
      (∀ k : K, φL (pL (MvPolynomial.C k)) = algebraMap K DM k) ∧
      φL (pL (MvPolynomial.X 0)) = C ∧
      φL (pL (MvPolynomial.X 1)) = Z ∧
      (∀ x : DM, C * x = x * C → Z * x = x * Z → ∀ l : L, φL l * x = x * φL l) := by
  classical
  intro L pL
  rcases evalCZ_hom (K := K) C Z hCZ with ⟨evalCZ, hevalCZ, hevalK, hevalX0, hevalX1⟩
  have heval_ne : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 → evalCZ p ≠ 0 := by
    intro p hp; rw [hevalCZ]; exact hCZ_ind p hp
  have heval_comm : ∀ p q : MvPolynomial (Fin 2) K, evalCZ p * evalCZ q = evalCZ q * evalCZ p := by
    intro p q; rw [← map_mul, mul_comm, map_mul]
  have hpL_inj : Function.Injective pL := IsFractionRing.injective (MvPolynomial (Fin 2) K) L
  have hdiv_surj : ∀ l : L, ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧ l = pL a * (pL b)⁻¹ := by
    intro l
    rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) l with ⟨a, b, hb, hEq⟩
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, by rw [← hEq, div_eq_mul_inv]⟩
  let numL : L → MvPolynomial (Fin 2) K := fun l => (hdiv_surj l).choose
  let denL : L → MvPolynomial (Fin 2) K := fun l => (hdiv_surj l).choose_spec.choose
  have hdenL : ∀ l, denL l ≠ 0 := fun l => (hdiv_surj l).choose_spec.choose_spec.1
  have hrepL : ∀ l, l = pL (numL l) * (pL (denL l))⁻¹ := fun l => (hdiv_surj l).choose_spec.choose_spec.2
  have hfrac_wd : ∀ a b c d : MvPolynomial (Fin 2) K, b ≠ 0 → d ≠ 0 →
      pL a * (pL b)⁻¹ = pL c * (pL d)⁻¹ → evalCZ a * (evalCZ b)⁻¹ = evalCZ c * (evalCZ d)⁻¹ := by
    intro a b c d hb hd heq
    have hpb : pL b ≠ 0 := fun h => hb (hpL_inj (h.trans (map_zero pL).symm))
    have hpd : pL d ≠ 0 := fun h => hd (hpL_inj (h.trans (map_zero pL).symm))
    have had : a * d = c * b := by
      apply hpL_inj
      rw [map_mul, map_mul]
      have h1 := congrArg (fun x : L => x * (pL b * pL d)) heq
      have hl : pL a * (pL b)⁻¹ * (pL b * pL d) = pL a * pL d := by
        rw [mul_assoc (pL a), ← mul_assoc (pL b)⁻¹, inv_mul_cancel₀ hpb, one_mul]
      have hr : pL c * (pL d)⁻¹ * (pL b * pL d) = pL c * pL b := by
        rw [mul_comm (pL b) (pL d), mul_assoc (pL c), ← mul_assoc (pL d)⁻¹, inv_mul_cancel₀ hpd, one_mul]
      rw [hl, hr] at h1
      exact h1
    have heb : evalCZ b ≠ 0 := heval_ne b hb
    have hed : evalCZ d ≠ 0 := heval_ne d hd
    have hev : evalCZ a * evalCZ d = evalCZ c * evalCZ b := by
      simpa only [map_mul] using congrArg evalCZ had
    apply mul_right_cancel₀ hed
    calc evalCZ a * (evalCZ b)⁻¹ * evalCZ d = evalCZ a * evalCZ d * (evalCZ b)⁻¹ := by
            rw [mul_assoc, ← comm_inv (heval_comm d b), mul_assoc]
      _ = evalCZ c * evalCZ b * (evalCZ b)⁻¹ := by rw [hev]
      _ = evalCZ c := by rw [mul_assoc, mul_inv_cancel₀ heb, mul_one]
      _ = evalCZ c * (evalCZ d)⁻¹ * evalCZ d := by rw [mul_assoc, inv_mul_cancel₀ hed, mul_one]
  let φL_fun : L → DM := fun l => evalCZ (numL l) * (evalCZ (denL l))⁻¹
  have hφL_eq : ∀ l a b, b ≠ 0 → l = pL a * (pL b)⁻¹ → φL_fun l = evalCZ a * (evalCZ b)⁻¹ := by
    intro l a b hb hl
    exact hfrac_wd (numL l) (denL l) a b (hdenL l) hb ((hrepL l).symm.trans hl)
  have hφL_one : φL_fun 1 = 1 := by
    rw [hφL_eq 1 1 1 one_ne_zero (by simp), map_one, inv_one, mul_one]
  have hφL_zero : φL_fun 0 = 0 := by
    rw [hφL_eq 0 0 1 one_ne_zero (by simp), map_zero, zero_mul]
  have hφL_add : ∀ x y : L, φL_fun (x + y) = φL_fun x + φL_fun y := by
    intro x y
    set a := numL x; set b := denL x; set c := numL y; set d := denL y
    have hb : b ≠ 0 := hdenL x
    have hd : d ≠ 0 := hdenL y
    have hbd : b * d ≠ 0 := mul_ne_zero hb hd
    have hpb : pL b ≠ 0 := fun h => hb (hpL_inj (h.trans (map_zero pL).symm))
    have hpd : pL d ≠ 0 := fun h => hd (hpL_inj (h.trans (map_zero pL).symm))
    have hsum : x + y = pL (a * d + c * b) * (pL (b * d))⁻¹ := by
      rw [hrepL x, hrepL y, map_add, map_mul, map_mul, map_mul, mul_inv_rev, add_mul]
      congr 1
      · calc pL a * (pL b)⁻¹ = pL a * (pL d * (pL d)⁻¹) * (pL b)⁻¹ := by
                rw [mul_inv_cancel₀ hpd, mul_one]
          _ = pL a * pL d * ((pL d)⁻¹ * (pL b)⁻¹) := by ring
      · calc pL c * (pL d)⁻¹ = pL c * (pL b * (pL b)⁻¹) * (pL d)⁻¹ := by
                rw [mul_inv_cancel₀ hpb, mul_one]
          _ = pL c * pL b * ((pL d)⁻¹ * (pL b)⁻¹) := by ring
    rw [hφL_eq (x + y) (a * d + c * b) (b * d) hbd hsum, map_add, map_mul, map_mul, map_mul,
        mul_inv_rev, add_mul]
    have heb : evalCZ b ≠ 0 := heval_ne b hb
    have hed : evalCZ d ≠ 0 := heval_ne d hd
    congr 1
    · rw [mul_assoc (evalCZ a), ← mul_assoc (evalCZ d), mul_inv_cancel₀ hed, one_mul]
    · change evalCZ c * evalCZ b * ((evalCZ d)⁻¹ * (evalCZ b)⁻¹) = evalCZ c * (evalCZ d)⁻¹
      calc evalCZ c * evalCZ b * ((evalCZ d)⁻¹ * (evalCZ b)⁻¹)
          = evalCZ c * (evalCZ b * (evalCZ d)⁻¹) * (evalCZ b)⁻¹ := by simp only [mul_assoc]
        _ = evalCZ c * ((evalCZ d)⁻¹ * evalCZ b) * (evalCZ b)⁻¹ := by rw [comm_inv (heval_comm b d)]
        _ = evalCZ c * (evalCZ d)⁻¹ * (evalCZ b * (evalCZ b)⁻¹) := by simp only [mul_assoc]
        _ = evalCZ c * (evalCZ d)⁻¹ := by rw [mul_inv_cancel₀ heb, mul_one]
  have hφL_mul : ∀ x y : L, φL_fun (x * y) = φL_fun x * φL_fun y := by
    intro x y
    set a := numL x; set b := denL x; set c := numL y; set d := denL y
    have hb : b ≠ 0 := hdenL x
    have hd : d ≠ 0 := hdenL y
    have hbd : b * d ≠ 0 := mul_ne_zero hb hd
    have hprod : x * y = pL (a * c) * (pL (b * d))⁻¹ := by
      rw [hrepL x, hrepL y, map_mul, map_mul, mul_inv_rev]
      ring
    rw [hφL_eq (x * y) (a * c) (b * d) hbd hprod, map_mul, map_mul, mul_inv_rev]
    have hcomm_b : (evalCZ c * (evalCZ d)⁻¹) * (evalCZ b)⁻¹ = (evalCZ b)⁻¹ * (evalCZ c * (evalCZ d)⁻¹) :=
      comm_inv (comm_mul (heval_comm b c) (comm_inv (heval_comm b d))).symm
    calc evalCZ a * evalCZ c * ((evalCZ d)⁻¹ * (evalCZ b)⁻¹)
        = evalCZ a * ((evalCZ c * (evalCZ d)⁻¹) * (evalCZ b)⁻¹) := by simp only [mul_assoc]
      _ = evalCZ a * ((evalCZ b)⁻¹ * (evalCZ c * (evalCZ d)⁻¹)) := by rw [hcomm_b]
      _ = evalCZ a * (evalCZ b)⁻¹ * (evalCZ c * (evalCZ d)⁻¹) := by simp only [mul_assoc]
  let φL : L →+* DM :=
    { toFun := φL_fun, map_one' := hφL_one, map_mul' := hφL_mul,
      map_zero' := hφL_zero, map_add' := hφL_add }
  have hφL_pL : ∀ p : MvPolynomial (Fin 2) K, φL (pL p) = evalCZ p := by
    intro p
    change φL_fun (pL p) = evalCZ p
    rw [hφL_eq (pL p) p 1 one_ne_zero (by simp), map_one, inv_one, mul_one]
  refine ⟨φL, fun k => ?_, ?_, ?_, fun x hCx hZx l => ?_⟩
  · rw [hφL_pL, hevalK]
  · rw [hφL_pL, hevalX0]
  · rw [hφL_pL, hevalX1]
  · rcases hdiv_surj l with ⟨a, b, _, rfl⟩
    rw [map_mul, map_inv₀, hφL_pL, hφL_pL]
    have ha : evalCZ a * x = x * evalCZ a := by
      rw [hevalCZ]; exact comm_evalCZ hCx hZx a
    have hb' : evalCZ b * x = x * evalCZ b := by
      rw [hevalCZ]; exact comm_evalCZ hCx hZx b
    exact (comm_mul ha.symm (comm_inv hb'.symm)).symm

private lemma w_alg_identities {DM : Type} [DivisionRing DM] (E F H U V C : DM)
    (hCE : C * E = E * C) (hCF : C * F = F * C) (hCH : C * H = H * C)
    (hCU : C * U = U * C) (hCV : C * V = V * C)
    (hHE : H * E = E * H + 2 * E) (hHF : H * F = F * H - 2 * F) (hEF : E * F = F * E + H)
    (hHU : H * U = U * H + U) (hHV : H * V = V * H - V)
    (hEU : E * U = U * E) (hEV : E * V = V * E + U) (hFU : F * U = U * F + V)
    (hFV : F * V = V * F) (hUV : U * V = V * U + 2 * (E * F + F * E) + H * H - C)
    (hE : E ≠ 0) (hU : U ≠ 0)
    (hQ : (4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V -
            (2 * (E * F + F * E) + H * H) * (2 * (E * F + F * E) + H * H) +
            2 * C * (2 * (E * F + F * E) + H * H) + (2 * (E * F + F * E) + H * H) + C) +
            (2 * (E * F + F * E) + H * H) * (2 * (E * F + F * E) + H * H) -
            2 * C * (2 * (E * F + F * E) + H * H) + (2 * (E * F + F * E) + H * H) - 3 * C -
            2 * ((2 * (E * F + F * E) + H * H) - C) * (U⁻¹ * (2 * E * V + U * H - U)) ≠ 0) :
    let Ω := 2 * (E * F + F * E) + H * H
    let s := U⁻¹ * (2 * E * V + U * H - U)
    let A := Ω - s * s + 1
    let Z := 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V - Ω * Ω + 2 * C * Ω + Ω + C
    let Q := Z + Ω * Ω - 2 * C * Ω + Ω - 3 * C - 2 * (Ω - C) * s
    U * U * A = E * Q ∧ U⁻¹ * E * U = E ∧ U⁻¹ * H * U = H + 1 ∧
    U⁻¹ * s * U = s + 1 - 2 * A * Q⁻¹ * (Ω - C) ∧
    U⁻¹ * A * U = (Ω + 2 * s + 1) - (U⁻¹ * s * U) * (U⁻¹ * s * U) + 1 ∧
    E * s = s * E ∧ H * s = s * H ∧ E * A = A * E ∧ H * A = A * H ∧ A * s = s * A + 2 * A ∧
    Z * E = E * Z ∧ Z * H = H * Z ∧ Z * U = U * Z ∧ Z * C = C * Z ∧
    Z * s = s * Z ∧ Z * A = A * Z ∧ C * s = s * C ∧ C * A = A * C := by
  intro Ω s A Z Q
  -- Derived commutator rearrangements
  have hFE : F * E = E * F - H := eq_sub_of_add_eq hEF.symm
  have hEH : E * H = H * E - 2 * E := eq_sub_of_add_eq hHE.symm
  have hFH : F * H = H * F + 2 * F := by rw [hHF]; abel
  have hUH : U * H = H * U - U := eq_sub_of_add_eq hHU.symm
  have hVH : V * H = H * V + V := by rw [hHV]; abel
  have hVE : V * E = E * V - U := eq_sub_of_add_eq hEV.symm
  have hUF : U * F = F * U - V := eq_sub_of_add_eq hFU.symm
  have hVU : V * U = U * V - (Ω - C) := by
    dsimp only [Ω]; rw [hUV]; abel
  have hOm1 : Ω = 4 * E * F + H * H - 2 * H := by
    dsimp only [Ω]; rw [hFE]; noncomm_ring
  have hOm2 : Ω = 4 * F * E + H * H + 2 * H := by
    dsimp only [Ω]; rw [hEF]; noncomm_ring
  -- Centrality of Ω in sl_2
  have hOmE : Ω * E = E * Ω := by
    have h1 : H * H * E = E * H * H + 4 * E * H + 4 * E := by
      calc H * H * E = H * (H * E) := by rw [mul_assoc]
        _ = H * (E * H + 2 * E) := by rw [hHE]
        _ = (H * E) * H + 2 * (H * E) := by noncomm_ring
        _ = (E * H + 2 * E) * H + 2 * (E * H + 2 * E) := by rw [hHE]
        _ = E * H * H + 4 * E * H + 4 * E := by noncomm_ring
    calc Ω * E = (4 * F * E + H * H + 2 * H) * E := by rw [hOm2]
      _ = 4 * (F * E) * E + H * H * E + 2 * (H * E) := by noncomm_ring
      _ = 4 * (E * F - H) * E + (E * H * H + 4 * E * H + 4 * E) + 2 * (E * H + 2 * E) := by
          rw [hFE, h1, hHE]
      _ = 4 * E * F * E - 4 * (H * E) + E * H * H + 6 * E * H + 8 * E := by noncomm_ring
      _ = 4 * E * F * E - 4 * (E * H + 2 * E) + E * H * H + 6 * E * H + 8 * E := by rw [hHE]
      _ = E * (4 * F * E + H * H + 2 * H) := by noncomm_ring
      _ = E * Ω := by rw [← hOm2]
  have hOmF : Ω * F = F * Ω := by
    have h1 : H * H * F = F * H * H - 4 * F * H + 4 * F := by
      calc H * H * F = H * (H * F) := by rw [mul_assoc]
        _ = H * (F * H - 2 * F) := by rw [hHF]
        _ = (H * F) * H - 2 * (H * F) := by noncomm_ring
        _ = (F * H - 2 * F) * H - 2 * (F * H - 2 * F) := by rw [hHF]
        _ = F * H * H - 4 * F * H + 4 * F := by noncomm_ring
    calc Ω * F = (4 * E * F + H * H - 2 * H) * F := by rw [hOm1]
      _ = 4 * (E * F) * F + H * H * F - 2 * (H * F) := by noncomm_ring
      _ = 4 * (F * E + H) * F + (F * H * H - 4 * F * H + 4 * F) - 2 * (F * H - 2 * F) := by
          rw [hEF, h1, hHF]
      _ = 4 * F * E * F + 4 * (H * F) + F * H * H - 6 * F * H + 8 * F := by noncomm_ring
      _ = 4 * F * E * F + 4 * (F * H - 2 * F) + F * H * H - 6 * F * H + 8 * F := by rw [hHF]
      _ = F * (4 * E * F + H * H - 2 * H) := by noncomm_ring
      _ = F * Ω := by rw [← hOm1]
  have hOmH : Ω * H = H * Ω := by
    calc Ω * H = Ω * (E * F - F * E) := by rw [hFE]; noncomm_ring
      _ = Ω * E * F - Ω * F * E := by noncomm_ring
      _ = E * Ω * F - F * Ω * E := by rw [hOmE, hOmF]
      _ = E * (F * Ω) - F * (E * Ω) := by rw [mul_assoc E, hOmF, mul_assoc F, hOmE]
      _ = (E * F - F * E) * Ω := by noncomm_ring
      _ = H * Ω := by rw [hFE]; noncomm_ring
  have hCOm : C * Ω = Ω * C := by
    dsimp only [Ω]
    exact comm_add (comm_mul (comm_ofNat C 2) (comm_add (comm_mul hCE hCF) (comm_mul hCF hCE)))
      (comm_mul hCH hCH)
  -- Us = U * s = 2 * E * V + U * H - U
  set Us : DM := 2 * E * V + U * H - U
  have hUs_def : U * s = Us := by
    dsimp only [s, Us]
    rw [mul_inv_cancel_left₀ hU]
  have hEUs : E * Us = Us * E := by
    calc E * Us = 2 * E * (E * V) + (E * U) * H - E * U := by dsimp only [Us]; noncomm_ring
      _ = 2 * E * (V * E + U) + U * (E * H) - U * E := by rw [hEV, hEU]; noncomm_ring
      _ = 2 * E * V * E + 2 * (E * U) + U * (H * E - 2 * E) - U * E := by rw [hEH]; noncomm_ring
      _ = 2 * E * V * E + 2 * (U * E) + U * H * E - 2 * U * E - U * E := by rw [hEU]; noncomm_ring
      _ = Us * E := by dsimp only [Us]; noncomm_ring
  have hHUs : H * Us = Us * H + Us := by
    calc H * Us = 2 * (H * E) * V + (H * U) * H - H * U := by dsimp only [Us]; noncomm_ring
      _ = 2 * (E * H + 2 * E) * V + (U * H + U) * H - (U * H + U) := by rw [hHE, hHU]
      _ = 2 * E * (H * V) + 4 * E * V + U * H * H - U := by noncomm_ring
      _ = 2 * E * (V * H - V) + 4 * E * V + U * H * H - U := by rw [hHV]
      _ = Us * H + Us := by dsimp only [Us]; noncomm_ring
  have hOmU : Ω * U = U * Ω + 2 * Us + U := by
    have h1 : H * H * U = U * H * H + 2 * U * H + U := by
      calc H * H * U = H * (H * U) := by rw [mul_assoc]
        _ = H * (U * H + U) := by rw [hHU]
        _ = (H * U) * H + H * U := by noncomm_ring
        _ = (U * H + U) * H + (U * H + U) := by rw [hHU]
        _ = U * H * H + 2 * U * H + U := by noncomm_ring
    calc Ω * U = (4 * E * F + H * H - 2 * H) * U := by rw [hOm1]
      _ = 4 * E * (F * U) + H * H * U - 2 * (H * U) := by noncomm_ring
      _ = 4 * E * (U * F + V) + (U * H * H + 2 * U * H + U) - 2 * (U * H + U) := by
          rw [hFU, h1, hHU]
      _ = 4 * (E * U) * F + 4 * E * V + U * H * H - U := by noncomm_ring
      _ = 4 * (U * E) * F + 4 * E * V + U * H * H - U := by rw [hEU]
      _ = U * (4 * E * F + H * H - 2 * H) + 2 * (2 * E * V + U * H - U) + U := by noncomm_ring
      _ = U * Ω + 2 * Us + U := by rw [← hOm1]
  have hOmV : Ω * V = V * Ω + 4 * F * U - 2 * H * V - 3 * V := by
    have h1 : H * H * V = V * H * H - 2 * V * H + V := by
      calc H * H * V = H * (H * V) := by rw [mul_assoc]
        _ = H * (V * H - V) := by rw [hHV]
        _ = (H * V) * H - H * V := by noncomm_ring
        _ = (V * H - V) * H - (V * H - V) := by rw [hHV]
        _ = V * H * H - 2 * V * H + V := by noncomm_ring
    calc Ω * V = (4 * F * E + H * H + 2 * H) * V := by rw [hOm2]
      _ = 4 * F * (E * V) + H * H * V + 2 * (H * V) := by noncomm_ring
      _ = 4 * F * (V * E + U) + (V * H * H - 2 * V * H + V) + 2 * (V * H - V) := by
          rw [hEV, h1, hHV]
      _ = 4 * (F * V) * E + 4 * F * U + V * H * H - V := by noncomm_ring
      _ = 4 * (V * F) * E + 4 * F * U + V * H * H - V := by rw [hFV]
      _ = V * (4 * F * E + H * H + 2 * H) + 4 * F * U - 2 * (V * H) - V := by noncomm_ring
      _ = V * Ω + 4 * F * U - 2 * (H * V + V) - V := by rw [← hOm2, hVH]
      _ = V * Ω + 4 * F * U - 2 * H * V - 3 * V := by noncomm_ring
  have hUUs : U * Us = Us * U + 2 * E * (Ω - C) - U * U := by
    calc U * Us = 2 * (U * E) * V + U * (U * H) - U * U := by dsimp only [Us]; noncomm_ring
      _ = 2 * (E * U) * V + U * (H * U - U) - U * U := by rw [← hEU, hUH]
      _ = 2 * E * (U * V) + U * H * U - 2 * U * U := by noncomm_ring
      _ = 2 * E * (V * U + Ω - C) + U * H * U - 2 * U * U := by
          have : U * V = V * U + Ω - C := by dsimp only [Ω]; rw [hUV]; abel
          rw [this]
      _ = (2 * E * V + U * H - U) * U + 2 * E * (Ω - C) - U * U := by noncomm_ring
      _ = Us * U + 2 * E * (Ω - C) - U * U := rfl
  have hUsU : Us * U = U * Us + U * U - 2 * E * (Ω - C) := by
    rw [hUUs]; abel
  have hOmUs : Ω * Us = Us * Ω + 2 * U * (Ω + 1) + Us := by
    have h4EHV : 4 * E * H * V = 2 * (H - 2) * (2 * E * V) := by
      calc 4 * E * H * V = 4 * (E * H) * V := by simp only [mul_assoc]
        _ = 4 * (H * E - 2 * E) * V := by rw [hEH]
        _ = 2 * (H - 2) * (2 * E * V) := by noncomm_ring
    have h8EFU : 8 * E * F * U = 2 * (Ω - H * H + 2 * H) * U := by
      have : 4 * E * F = Ω - H * H + 2 * H := by rw [hOm1]; abel
      calc 8 * E * F * U = 2 * (4 * E * F) * U := by noncomm_ring
        _ = 2 * (Ω - H * H + 2 * H) * U := by rw [this]
    have h2UsH : 2 * Us * (H - 1) = 2 * (H - 2) * Us := by
      have : Us * H = H * Us - Us := eq_sub_of_add_eq hHUs.symm
      calc 2 * Us * (H - 1) = 2 * (Us * H) - 2 * Us := by noncomm_ring
        _ = 2 * (H * Us - Us) - 2 * Us := by rw [this]
        _ = 2 * (H - 2) * Us := by noncomm_ring
    have hHHU : H * H * U = U * H * H + 2 * U * H + U := by
      calc H * H * U = H * (H * U) := by rw [mul_assoc]
        _ = H * (U * H + U) := by rw [hHU]
        _ = (H * U) * H + H * U := by noncomm_ring
        _ = (U * H + U) * H + (U * H + U) := by rw [hHU]
        _ = U * H * H + 2 * U * H + U := by noncomm_ring
    calc Ω * Us = Ω * (2 * E * V + U * (H - 1)) := by dsimp only [Us]; noncomm_ring
      _ = 2 * (Ω * E) * V + (Ω * U) * (H - 1) := by noncomm_ring
      _ = 2 * E * (Ω * V) + (U * Ω + 2 * Us + U) * (H - 1) := by rw [hOmE, hOmU]; noncomm_ring
      _ = 2 * E * (V * Ω + 4 * F * U - 2 * H * V - 3 * V) +
            U * (Ω * H - Ω) + 2 * Us * (H - 1) + U * (H - 1) := by rw [hOmV]; noncomm_ring
      _ = 2 * E * V * Ω + 8 * E * F * U - 4 * E * H * V - 6 * E * V +
            U * (H * Ω - Ω) + 2 * (H - 2) * Us + U * (H - 1) := by rw [hOmH, h2UsH]; noncomm_ring
      _ = (2 * E * V + U * H - U) * Ω + 2 * (Ω - H * H + 2 * H) * U -
            2 * (H - 2) * (2 * E * V) - 6 * E * V +
            2 * (H - 2) * (2 * E * V + U * (H - 1)) + U * (H - 1) := by
          rw [h8EFU, h4EHV]; dsimp only [Us]; noncomm_ring
      _ = Us * Ω + 2 * (Ω * U) - 2 * (H * H * U) + 4 * (H * U) - 6 * E * V +
            2 * (H * U) * (H - 1) - 4 * U * (H - 1) + U * (H - 1) := by
          dsimp only [Us]; noncomm_ring
      _ = Us * Ω + 2 * (U * Ω + 2 * Us + U) - 2 * (U * H * H + 2 * U * H + U) +
            4 * (U * H + U) - 6 * E * V +
            2 * (U * H + U) * (H - 1) - 3 * U * (H - 1) := by rw [hOmU, hHHU, hHU]; noncomm_ring
      _ = Us * Ω + 2 * U * (Ω + 1) + Us + 3 * Us - 6 * E * V - 3 * U * H + 3 * U := by
          noncomm_ring
      _ = Us * Ω + 2 * U * (Ω + 1) + Us := by dsimp only [Us]; noncomm_ring
  -- Key degree-3 identity B: U*U*(Ω + 1) - Us*Us + U*Us = E*(Wpart + 2*Ω - 2*C)
  set Wpart : DM := 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V
  have hQ_eq : Q = Wpart + 2 * Ω - 2 * C - 2 * (Ω - C) * s := by
    dsimp only [Q, Z, Wpart]; noncomm_ring
  have hIdB : U * U * (Ω + 1) - Us * Us + U * Us = E * (Wpart + 2 * Ω - 2 * C) := by
    have h4EF : 4 * E * F = Ω - H * H + 2 * H := by rw [hOm1]; abel
    have hOmU2 : Ω * (U * U) = U * U * Ω + 4 * U * Us + 4 * U * U - 4 * E * (Ω - C) := by
      calc Ω * (U * U) = (Ω * U) * U := by rw [mul_assoc]
        _ = (U * Ω + 2 * Us + U) * U := by rw [hOmU]
        _ = U * (Ω * U) + 2 * (Us * U) + U * U := by noncomm_ring
        _ = U * (U * Ω + 2 * Us + U) + 2 * (U * Us + U * U - 2 * E * (Ω - C)) + U * U := by
            rw [hOmU, hUsU]
        _ = U * U * Ω + 4 * U * Us + 4 * U * U - 4 * E * (Ω - C) := by noncomm_ring
    have hHU2 : H * (U * U) = U * U * (H + 2) := by
      calc H * (U * U) = (H * U) * U := by rw [mul_assoc]
        _ = (U * H + U) * U := by rw [hHU]
        _ = U * (H * U) + U * U := by noncomm_ring
        _ = U * (U * H + U) + U * U := by rw [hHU]
        _ = U * U * (H + 2) := by noncomm_ring
    have hH2U2 : H * H * (U * U) = U * U * (H + 2) * (H + 2) := by
      calc H * H * (U * U) = H * (H * (U * U)) := by rw [mul_assoc]
        _ = H * (U * U * (H + 2)) := by rw [hHU2]
        _ = (H * (U * U)) * (H + 2) := by rw [← mul_assoc]
        _ = U * U * (H + 2) * (H + 2) := by rw [hHU2]
    have hEHUV : E * H * (U * V + V * U) = 2 * E * U * V * H - E * H * (Ω - C) := by
      have h1 : H * U * V = U * V * H := by
        calc H * U * V = (H * U) * V := rfl
          _ = (U * H + U) * V := by rw [hHU]
          _ = U * (H * V) + U * V := by noncomm_ring
          _ = U * (V * H - V) + U * V := by rw [hHV]
          _ = U * V * H := by noncomm_ring
      calc E * H * (U * V + V * U) = E * H * (U * V + (U * V - (Ω - C))) := by rw [hVU]
        _ = 2 * E * (H * U * V) - E * H * (Ω - C) := by noncomm_ring
        _ = 2 * E * (U * V * H) - E * H * (Ω - C) := by rw [h1]
        _ = 2 * E * U * V * H - E * H * (Ω - C) := by noncomm_ring
    have hEW : E * (Wpart + 2 * Ω - 2 * C) =
        U * U * Ω + 8 * E * U * V + U * U * (2 * H - H * H) -
        4 * E * U * V * H + 2 * E * (Ω - C) * (H - 1) - 4 * E * E * V * V := by
      have hHOmC : H * (Ω - C) = (Ω - C) * H := comm_sub hOmH.symm hCH.symm
      calc E * (Wpart + 2 * Ω - 2 * C)
          = (4 * E * F) * (U * U) - 2 * (E * H * (U * V + V * U)) - 4 * E * E * V * V +
              2 * E * (Ω - C) := by dsimp only [Wpart]; noncomm_ring
        _ = (Ω - H * H + 2 * H) * (U * U) - 2 * (2 * E * U * V * H - E * H * (Ω - C)) -
              4 * E * E * V * V + 2 * E * (Ω - C) := by rw [h4EF, hEHUV]
        _ = Ω * (U * U) - H * H * (U * U) + 2 * (H * (U * U)) - 4 * E * U * V * H +
              2 * E * (H * (Ω - C)) - 4 * E * E * V * V + 2 * E * (Ω - C) := by noncomm_ring
        _ = (U * U * Ω + 4 * U * Us + 4 * U * U - 4 * E * (Ω - C)) -
              U * U * (H + 2) * (H + 2) + 2 * (U * U * (H + 2)) - 4 * E * U * V * H +
              2 * E * ((Ω - C) * H) - 4 * E * E * V * V + 2 * E * (Ω - C) := by
            rw [hOmU2, hH2U2, hHU2, hHOmC]
        _ = U * U * Ω + 4 * U * (2 * E * V + U * H - U) + 4 * U * U -
              U * U * (H + 2) * (H + 2) + 2 * U * U * (H + 2) - 4 * E * U * V * H +
              2 * E * (Ω - C) * (H - 1) - 4 * E * E * V * V := by dsimp only [Us]; noncomm_ring
        _ = U * U * Ω + 8 * (U * E) * V + U * U * (2 * H - H * H) -
              4 * E * U * V * H + 2 * E * (Ω - C) * (H - 1) - 4 * E * E * V * V := by noncomm_ring
        _ = U * U * Ω + 8 * E * U * V + U * U * (2 * H - H * H) -
              4 * E * U * V * H + 2 * E * (Ω - C) * (H - 1) - 4 * E * E * V * V := by
            rw [← hEU]; noncomm_ring
    have hUs2 : Us * Us = 4 * E * E * V * V - 6 * E * U * V + 4 * E * U * V * H -
        2 * E * (Ω - C) * (H - 1) + U * U * (H * H - H) := by
      have ht1 : (2 * E * V) * (2 * E * V) = 4 * E * E * V * V - 4 * E * U * V := by
        calc (2 * E * V) * (2 * E * V) = 4 * E * (V * E) * V := by noncomm_ring
          _ = 4 * E * (E * V - U) * V := by rw [hVE]
          _ = 4 * E * E * V * V - 4 * E * U * V := by noncomm_ring
      have ht2 : (2 * E * V) * (U * (H - 1)) =
          2 * E * U * V * (H - 1) - 2 * E * (Ω - C) * (H - 1) := by
        calc (2 * E * V) * (U * (H - 1)) = 2 * E * (V * U) * (H - 1) := by noncomm_ring
          _ = 2 * E * (U * V - (Ω - C)) * (H - 1) := by rw [hVU]
          _ = 2 * E * U * V * (H - 1) - 2 * E * (Ω - C) * (H - 1) := by noncomm_ring
      have ht3 : (U * (H - 1)) * (2 * E * V) = 2 * E * U * V * H := by
        have h1 : (H - 1) * E = E * (H + 1) := by rw [sub_mul, one_mul, hHE]; noncomm_ring
        have h2 : (H + 1) * V = V * H := by rw [add_mul, one_mul, hHV]; abel
        calc (U * (H - 1)) * (2 * E * V) = 2 * U * ((H - 1) * E) * V := by noncomm_ring
          _ = 2 * U * (E * (H + 1)) * V := by rw [h1]
          _ = 2 * (U * E) * ((H + 1) * V) := by noncomm_ring
          _ = 2 * (E * U) * (V * H) := by rw [← hEU, h2]
          _ = 2 * E * U * V * H := by noncomm_ring
      have ht4 : (U * (H - 1)) * (U * (H - 1)) = U * U * (H * H - H) := by
        calc (U * (H - 1)) * (U * (H - 1)) = U * (H * U - U) * (H - 1) := by noncomm_ring
          _ = U * (U * H) * (H - 1) := by rw [hHU]; noncomm_ring
          _ = U * U * (H * H - H) := by noncomm_ring
      calc Us * Us = (2 * E * V + U * (H - 1)) * (2 * E * V + U * (H - 1)) := by
              dsimp only [Us]; noncomm_ring
        _ = (2 * E * V) * (2 * E * V) + (2 * E * V) * (U * (H - 1)) +
              (U * (H - 1)) * (2 * E * V) + (U * (H - 1)) * (U * (H - 1)) := by noncomm_ring
        _ = (4 * E * E * V * V - 4 * E * U * V) +
              (2 * E * U * V * (H - 1) - 2 * E * (Ω - C) * (H - 1)) +
              (2 * E * U * V * H) + (U * U * (H * H - H)) := by rw [ht1, ht2, ht3, ht4]
        _ = 4 * E * E * V * V - 6 * E * U * V + 4 * E * U * V * H -
              2 * E * (Ω - C) * (H - 1) + U * U * (H * H - H) := by noncomm_ring
    have hUUs_exp : U * Us = 2 * E * U * V + U * U * (H - 1) := by
      calc U * Us = 2 * (U * E) * V + U * U * H - U * U := by dsimp only [Us]; noncomm_ring
        _ = 2 * (E * U) * V + U * U * H - U * U := by rw [← hEU]
        _ = 2 * E * U * V + U * U * (H - 1) := by noncomm_ring
    rw [hEW, hUs2, hUUs_exp]
    noncomm_ring
  -- Deduce U * U * A = E * Q
  have hU2A : U * U * A = E * Q := by
    have hU2s2 : U * U * (s * s) = Us * Us + 2 * E * (Ω - C) * s - U * Us := by
      calc U * U * (s * s) = U * (U * s) * s := by simp only [mul_assoc]
        _ = (U * Us) * s := by rw [hUs_def]
        _ = (Us * U + 2 * E * (Ω - C) - U * U) * s := by rw [hUUs]
        _ = Us * (U * s) + 2 * E * (Ω - C) * s - U * (U * s) := by noncomm_ring
        _ = Us * Us + 2 * E * (Ω - C) * s - U * Us := by rw [hUs_def]
    calc U * U * A = U * U * (Ω + 1) - U * U * (s * s) := by dsimp only [A]; noncomm_ring
      _ = U * U * (Ω + 1) - (Us * Us + 2 * E * (Ω - C) * s - U * Us) := by rw [hU2s2]
      _ = (U * U * (Ω + 1) - Us * Us + U * Us) - 2 * E * (Ω - C) * s := by abel
      _ = E * (Wpart + 2 * Ω - 2 * C) - 2 * E * (Ω - C) * s := by rw [hIdB]
      _ = E * (Wpart + 2 * Ω - 2 * C - 2 * (Ω - C) * s) := by noncomm_ring
      _ = E * Q := by rw [← hQ_eq]
  -- Deduce U-conjugation identities
  have hU_E : U⁻¹ * E * U = E := by
    calc U⁻¹ * E * U = U⁻¹ * (E * U) := by rw [mul_assoc]
      _ = U⁻¹ * (U * E) := by rw [hEU]
      _ = E := inv_mul_cancel_left₀ hU E
  have hU_H : U⁻¹ * H * U = H + 1 := by
    rw [mul_assoc, hHU, mul_add, inv_mul_cancel_left₀ hU, inv_mul_cancel₀ hU]
  have hU_Om : U⁻¹ * Ω * U = Ω + 2 * s + 1 := by
    rw [mul_assoc, hOmU, mul_add, mul_add, inv_mul_cancel_left₀ hU, inv_mul_cancel₀ hU]
    have h2 : U⁻¹ * (2 * Us) = 2 * s := by
      have hc2 : U⁻¹ * (2 : DM) = (2 : DM) * U⁻¹ := by noncomm_ring
      calc U⁻¹ * (2 * Us) = (U⁻¹ * 2) * Us := by rw [mul_assoc]
        _ = 2 * (U⁻¹ * Us) := by rw [hc2, mul_assoc]
        _ = 2 * s := by rw [← hUs_def, inv_mul_cancel_left₀ hU]
    rw [h2]
  have hU_s : U⁻¹ * s * U = s + 1 - 2 * A * Q⁻¹ * (Ω - C) := by
    have hAQ : (U * U)⁻¹ * E = A * Q⁻¹ := by
      have hUUne : U * U ≠ 0 := mul_ne_zero hU hU
      apply mul_left_cancel₀ hUUne
      apply mul_right_cancel₀ hQ
      calc U * U * ((U * U)⁻¹ * E) * Q = (U * U * (U * U)⁻¹) * (E * Q) := by simp only [mul_assoc]
        _ = E * Q := by rw [mul_inv_cancel₀ hUUne, one_mul]
        _ = U * U * A := hU2A.symm
        _ = U * U * (A * Q⁻¹) * Q := by
            rw [mul_assoc (U * U), mul_assoc A, inv_mul_cancel₀ hQ, mul_one]
    have hUUinv : U⁻¹ * U⁻¹ = (U * U)⁻¹ := (mul_inv_rev U U).symm
    have hsU : U * s * U = U * U * (s + 1) - 2 * E * (Ω - C) := by
      calc U * s * U = Us * U := by rw [hUs_def]
        _ = U * Us + U * U - 2 * E * (Ω - C) := hUsU
        _ = U * (U * s) + U * U - 2 * E * (Ω - C) := by rw [hUs_def]
        _ = U * U * (s + 1) - 2 * E * (Ω - C) := by noncomm_ring
    have hc2 : (U * U)⁻¹ * (2 : DM) = (2 : DM) * (U * U)⁻¹ := by noncomm_ring
    calc U⁻¹ * s * U = U⁻¹ * (U⁻¹ * U) * s * U := by rw [inv_mul_cancel₀ hU, mul_one]
      _ = U⁻¹ * U⁻¹ * (U * s * U) := by simp only [mul_assoc]
      _ = U⁻¹ * U⁻¹ * (U * U * (s + 1) - 2 * E * (Ω - C)) := by rw [hsU]
      _ = (U * U)⁻¹ * (U * U) * (s + 1) - ((U * U)⁻¹ * 2) * E * (Ω - C) := by
          rw [mul_sub, hUUinv]; simp only [mul_assoc]
      _ = s + 1 - 2 * ((U * U)⁻¹ * E) * (Ω - C) := by
          rw [inv_mul_cancel₀ (mul_ne_zero hU hU), one_mul, hc2]; simp only [mul_assoc]
      _ = s + 1 - 2 * A * Q⁻¹ * (Ω - C) := by rw [hAQ]; simp only [mul_assoc]
  have hU_A : U⁻¹ * A * U = (Ω + 2 * s + 1) - (U⁻¹ * s * U) * (U⁻¹ * s * U) + 1 := by
    have hs2 : U⁻¹ * (s * s) * U = (U⁻¹ * s * U) * (U⁻¹ * s * U) := by
      simp only [mul_assoc, mul_inv_cancel_left₀ hU]
    calc U⁻¹ * A * U = U⁻¹ * Ω * U - U⁻¹ * (s * s) * U + U⁻¹ * 1 * U := by
            dsimp only [A]; noncomm_ring
      _ = (Ω + 2 * s + 1) - (U⁻¹ * s * U) * (U⁻¹ * s * U) + 1 := by
            rw [hU_Om, hs2, mul_one, inv_mul_cancel₀ hU]
  -- Commutators among E, H, s, A (for the 6 Weyl relations)
  have hEs : E * s = s * E := by
    apply mul_left_cancel₀ hU
    calc U * (E * s) = E * (U * s) := by rw [← mul_assoc, ← hEU, mul_assoc]
      _ = E * Us := by rw [hUs_def]
      _ = Us * E := hEUs
      _ = U * (s * E) := by rw [← hUs_def, mul_assoc]
  have hHs : H * s = s * H := by
    apply mul_left_cancel₀ hU
    calc U * (H * s) = (U * H) * s := by rw [mul_assoc]
      _ = (H * U - U) * s := by rw [hUH]
      _ = H * Us - Us := by rw [sub_mul, mul_assoc, hUs_def]
      _ = Us * H := by rw [hHUs]; abel
      _ = U * (s * H) := by rw [← hUs_def, mul_assoc]
  have hEA : E * A = A * E := by
    dsimp only [A]
    exact comm_add (comm_sub hOmE.symm (comm_mul hEs hEs)) (by simp)
  have hHA : H * A = A * H := by
    dsimp only [A]
    exact comm_add (comm_sub hOmH.symm (comm_mul hHs hHs)) (by simp)
  have hOms : Ω * s - s * Ω = 2 * A := by
    apply mul_left_cancel₀ hU
    have hUOm : U * Ω = Ω * U - 2 * Us - U := by rw [hOmU]; abel
    calc U * (Ω * s - s * Ω) = (U * Ω) * s - (U * s) * Ω := by noncomm_ring
      _ = (Ω * U - 2 * Us - U) * s - Us * Ω := by rw [hUOm, hUs_def]
      _ = Ω * (U * s) - Us * Ω - 2 * Us * s - U * s := by noncomm_ring
      _ = (Ω * Us - Us * Ω) - 2 * Us * s - Us := by rw [hUs_def]
      _ = (2 * U * (Ω + 1) + Us) - 2 * (U * s) * s - Us := by rw [hOmUs, ← hUs_def]; noncomm_ring
      _ = 2 * U * (Ω - s * s + 1) := by noncomm_ring
      _ = U * (2 * A) := by dsimp only [A]; noncomm_ring
  have hAs : A * s = s * A + 2 * A := by
    have : A * s - s * A = 2 * A := by
      have hss : s * s * s = s * (s * s) := mul_assoc s s s
      calc A * s - s * A = (Ω - s * s + 1) * s - s * (Ω - s * s + 1) := rfl
        _ = Ω * s - s * Ω := by noncomm_ring
        _ = 2 * A := hOms
    rw [← this]; abel
  -- Centrality of Z with respect to E, F, H, U, V, C
  have hWE : Wpart * E = E * Wpart := by
    have hU2E : U * U * E = E * U * U := by
      calc U * U * E = U * (U * E) := by rw [mul_assoc]
        _ = U * (E * U) := by rw [← hEU]
        _ = (U * E) * U := by rw [← mul_assoc]
        _ = E * U * U := by rw [← hEU]
    have h1 : 4 * F * U * U * E - E * (4 * F * U * U) = -(4 * H * U * U) := by
      calc 4 * F * U * U * E - E * (4 * F * U * U)
          = 4 * F * (U * U * E) - 4 * (E * F) * U * U := by noncomm_ring
        _ = 4 * (F * E) * U * U - 4 * (F * E + H) * U * U := by rw [hU2E, hEF]; noncomm_ring
        _ = -(4 * H * U * U) := by noncomm_ring
    have h2 : (U * V + V * U) * E = E * (U * V + V * U) - 2 * U * U := by
      calc (U * V + V * U) * E = U * (V * E) + V * (U * E) := by noncomm_ring
        _ = U * (E * V - U) + V * (E * U) := by rw [hVE, ← hEU]
        _ = (U * E) * V - U * U + (V * E) * U := by noncomm_ring
        _ = (E * U) * V - U * U + (E * V - U) * U := by rw [← hEU, hVE]
        _ = E * (U * V + V * U) - 2 * U * U := by noncomm_ring
    have h3 : (2 * H * (U * V + V * U)) * E - E * (2 * H * (U * V + V * U)) =
        4 * E * (U * V + V * U) - 4 * H * U * U := by
      calc (2 * H * (U * V + V * U)) * E - E * (2 * H * (U * V + V * U))
          = 2 * H * ((U * V + V * U) * E) - 2 * (E * H) * (U * V + V * U) := by noncomm_ring
        _ = 2 * H * (E * (U * V + V * U) - 2 * U * U) -
              2 * (H * E - 2 * E) * (U * V + V * U) := by rw [h2, hEH]
        _ = 4 * E * (U * V + V * U) - 4 * H * U * U := by noncomm_ring
    have hV2E : V * V * E = E * V * V - U * V - V * U := by
      calc V * V * E = V * (V * E) := by rw [mul_assoc]
        _ = V * (E * V - U) := by rw [hVE]
        _ = (V * E) * V - V * U := by noncomm_ring
        _ = (E * V - U) * V - V * U := by rw [hVE]
        _ = E * V * V - U * V - V * U := by noncomm_ring
    have h4 : (4 * E * V * V) * E - E * (4 * E * V * V) = -(4 * E * (U * V + V * U)) := by
      calc (4 * E * V * V) * E - E * (4 * E * V * V)
          = 4 * E * (V * V * E) - 4 * E * E * V * V := by noncomm_ring
        _ = 4 * E * (E * V * V - U * V - V * U) - 4 * E * E * V * V := by rw [hV2E]
        _ = -(4 * E * (U * V + V * U)) := by noncomm_ring
    have hdiff : Wpart * E - E * Wpart = 0 := by
      calc Wpart * E - E * Wpart
          = (4 * F * U * U * E - E * (4 * F * U * U)) -
            ((2 * H * (U * V + V * U)) * E - E * (2 * H * (U * V + V * U))) -
            ((4 * E * V * V) * E - E * (4 * E * V * V)) := by dsimp only [Wpart]; noncomm_ring
        _ = -(4 * H * U * U) - (4 * E * (U * V + V * U) - 4 * H * U * U) -
            (-(4 * E * (U * V + V * U))) := by rw [h1, h3, h4]
        _ = 0 := by abel
    exact sub_eq_zero.mp hdiff
  have hWF : Wpart * F = F * Wpart := by
    have hU2F : U * U * F = F * U * U - U * V - V * U := by
      calc U * U * F = U * (U * F) := by rw [mul_assoc]
        _ = U * (F * U - V) := by rw [hUF]
        _ = (U * F) * U - U * V := by noncomm_ring
        _ = (F * U - V) * U - U * V := by rw [hUF]
        _ = F * U * U - U * V - V * U := by noncomm_ring
    have h1 : (4 * F * U * U) * F - F * (4 * F * U * U) = -(4 * F * (U * V + V * U)) := by
      calc (4 * F * U * U) * F - F * (4 * F * U * U)
          = 4 * F * (U * U * F) - 4 * F * F * U * U := by noncomm_ring
        _ = 4 * F * (F * U * U - U * V - V * U) - 4 * F * F * U * U := by rw [hU2F]
        _ = -(4 * F * (U * V + V * U)) := by noncomm_ring
    have h2 : (U * V + V * U) * F = F * (U * V + V * U) - 2 * V * V := by
      calc (U * V + V * U) * F = U * (V * F) + V * (U * F) := by noncomm_ring
        _ = U * (F * V) + V * (F * U - V) := by rw [← hFV, hUF]
        _ = (U * F) * V + (V * F) * U - V * V := by noncomm_ring
        _ = (F * U - V) * V + (F * V) * U - V * V := by rw [hUF, ← hFV]
        _ = F * (U * V + V * U) - 2 * V * V := by noncomm_ring
    have h3 : (2 * H * (U * V + V * U)) * F - F * (2 * H * (U * V + V * U)) =
        -(4 * F * (U * V + V * U)) - 4 * H * V * V := by
      calc (2 * H * (U * V + V * U)) * F - F * (2 * H * (U * V + V * U))
          = 2 * H * ((U * V + V * U) * F) - 2 * (F * H) * (U * V + V * U) := by noncomm_ring
        _ = 2 * H * (F * (U * V + V * U) - 2 * V * V) -
              2 * (H * F + 2 * F) * (U * V + V * U) := by rw [h2, hFH]
        _ = -(4 * F * (U * V + V * U)) - 4 * H * V * V := by noncomm_ring
    have hV2F : V * V * F = F * V * V := by
      calc V * V * F = V * (V * F) := by rw [mul_assoc]
        _ = V * (F * V) := by rw [← hFV]
        _ = (V * F) * V := by rw [← mul_assoc]
        _ = F * V * V := by rw [← hFV]
    have h4 : (4 * E * V * V) * F - F * (4 * E * V * V) = 4 * H * V * V := by
      calc (4 * E * V * V) * F - F * (4 * E * V * V)
          = 4 * E * (V * V * F) - 4 * (F * E) * V * V := by noncomm_ring
        _ = 4 * (E * F) * V * V - 4 * (E * F - H) * V * V := by rw [hV2F, hFE]; noncomm_ring
        _ = 4 * H * V * V := by noncomm_ring
    have hdiff : Wpart * F - F * Wpart = 0 := by
      calc Wpart * F - F * Wpart
          = (4 * F * U * U * F - F * (4 * F * U * U)) -
            ((2 * H * (U * V + V * U)) * F - F * (2 * H * (U * V + V * U))) -
            ((4 * E * V * V) * F - F * (4 * E * V * V)) := by dsimp only [Wpart]; noncomm_ring
        _ = -(4 * F * (U * V + V * U)) - (-(4 * F * (U * V + V * U)) - 4 * H * V * V) -
            (4 * H * V * V) := by rw [h1, h3, h4]
        _ = 0 := by abel
    exact sub_eq_zero.mp hdiff
  have hZE : Z * E = E * Z := by
    have hZdef : Z = Wpart - Ω * Ω + 2 * C * Ω + Ω + C := by dsimp only [Z, Wpart]
    rw [hZdef]
    exact (comm_add (comm_add (comm_add (comm_sub hWE.symm (comm_mul hOmE.symm hOmE.symm))
      (comm_mul (comm_mul (comm_ofNat E 2) hCE.symm) hOmE.symm)) hOmE.symm) hCE.symm).symm
  have hZF : Z * F = F * Z := by
    have hZdef : Z = Wpart - Ω * Ω + 2 * C * Ω + Ω + C := by dsimp only [Z, Wpart]
    rw [hZdef]
    exact (comm_add (comm_add (comm_add (comm_sub hWF.symm (comm_mul hOmF.symm hOmF.symm))
      (comm_mul (comm_mul (comm_ofNat F 2) hCF.symm) hOmF.symm)) hOmF.symm) hCF.symm).symm
  have hZH : Z * H = H * Z := by
    have hHdef : H = E * F - F * E := by rw [hFE]; abel
    rw [hHdef]
    exact comm_sub (comm_mul hZE hZF) (comm_mul hZF hZE)
  have hZC : Z * C = C * Z := by
    have hWC : C * Wpart = Wpart * C := by
      dsimp only [Wpart]
      exact comm_sub (comm_sub (comm_mul (comm_mul (comm_mul (comm_ofNat C 4) hCF) hCU) hCU)
        (comm_mul (comm_mul (comm_ofNat C 2) hCH) (comm_add (comm_mul hCU hCV) (comm_mul hCV hCU))))
        (comm_mul (comm_mul (comm_mul (comm_ofNat C 4) hCE) hCV) hCV)
    have hZdef : Z = Wpart - Ω * Ω + 2 * C * Ω + Ω + C := by dsimp only [Z, Wpart]
    rw [hZdef]
    exact (comm_add (comm_add (comm_add (comm_sub hWC (comm_mul hCOm hCOm))
      (comm_mul (comm_mul (comm_ofNat C 2) rfl) hCOm)) hCOm) rfl).symm
  have hZU : Z * U = U * Z := by
    apply mul_left_cancel₀ hE
    have hEZ_eq : E * Z = U * U * (Ω + 1) - Us * Us + U * Us - E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) := by
      have : E * (Wpart + 2 * Ω - 2 * C) = E * Z + E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) := by
        dsimp only [Z, Wpart]; noncomm_ring
      rw [← hIdB] at this
      rw [this]; abel
    have h1 : (U * U * (Ω + 1)) * U - U * (U * U * (Ω + 1)) = 2 * U * U * Us + U * U * U := by
      calc (U * U * (Ω + 1)) * U - U * (U * U * (Ω + 1))
          = U * U * (Ω * U) - U * U * U * Ω := by noncomm_ring
        _ = U * U * (U * Ω + 2 * Us + U) - U * U * U * Ω := by rw [hOmU]
        _ = 2 * U * U * Us + U * U * U := by noncomm_ring
    have h2 : (Us * Us) * U - U * (Us * Us) =
        2 * U * U * Us + 2 * U * U * U - 4 * E * U * (Ω - C) - 4 * E * Us - 2 * E * U -
        2 * E * (Ω * Us + Us * Ω) + 4 * E * C * Us := by
      have hUsU2 : Us * (U * U) = U * U * Us + 2 * U * U * U - 4 * E * U * (Ω - C) -
          2 * E * (2 * Us + U) := by
        calc Us * (U * U) = (Us * U) * U := by rw [mul_assoc]
          _ = (U * Us + U * U - 2 * E * (Ω - C)) * U := by rw [hUsU]
          _ = U * (Us * U) + U * U * U - 2 * E * (Ω * U - C * U) := by noncomm_ring
          _ = U * (U * Us + U * U - 2 * E * (Ω - C)) + U * U * U -
                2 * E * (U * Ω + 2 * Us + U - U * C) := by rw [hUsU, hOmU, hCU]
          _ = U * U * Us + 2 * U * U * U - 2 * (U * E) * (Ω - C) -
                2 * E * U * (Ω - C) - 2 * E * (2 * Us + U) := by noncomm_ring
          _ = U * U * Us + 2 * U * U * U - 4 * E * U * (Ω - C) -
                2 * E * (2 * Us + U) := by rw [← hEU]; noncomm_ring
      have hCUs : C * Us = Us * C := by
        dsimp only [Us]
        exact comm_sub (comm_add (comm_mul (comm_mul (comm_ofNat C 2) hCE) hCV) (comm_mul hCU hCH)) hCU
      calc (Us * Us) * U - U * (Us * Us)
          = Us * (Us * U) - (U * Us) * Us := by noncomm_ring
        _ = Us * (U * Us + U * U - 2 * E * (Ω - C)) -
              (Us * U + 2 * E * (Ω - C) - U * U) * Us := by
            rw [show Us * (Us * U) = Us * (U * Us + U * U - 2 * E * (Ω - C)) by rw [hUsU],
                show (U * Us) * Us = (Us * U + 2 * E * (Ω - C) - U * U) * Us by rw [hUUs]]
        _ = Us * (U * U) + U * U * Us - 2 * (Us * E) * (Ω - C) - 2 * E * (Ω - C) * Us := by
            noncomm_ring
        _ = (U * U * Us + 2 * U * U * U - 4 * E * U * (Ω - C) - 2 * E * (2 * Us + U)) +
              U * U * Us - 2 * (E * Us) * (Ω - C) - 2 * E * (Ω - C) * Us := by
            rw [hUsU2, ← hEUs]
        _ = 2 * U * U * Us + 2 * U * U * U - 4 * E * U * (Ω - C) - 4 * E * Us - 2 * E * U -
              2 * E * (Ω * Us + Us * Ω) + 2 * E * (Us * C + C * Us) := by noncomm_ring
        _ = 2 * U * U * Us + 2 * U * U * U - 4 * E * U * (Ω - C) - 4 * E * Us - 2 * E * U -
              2 * E * (Ω * Us + Us * Ω) + 4 * E * C * Us := by
            rw [← hCUs]; noncomm_ring
    have h3 : (U * Us) * U - U * (U * Us) = U * U * U - 2 * E * U * (Ω - C) := by
      calc (U * Us) * U - U * (U * Us) = U * (Us * U - U * Us) := by noncomm_ring
        _ = U * (U * U - 2 * E * (Ω - C)) := by rw [hUsU]; noncomm_ring
        _ = U * U * U - 2 * (U * E) * (Ω - C) := by noncomm_ring
        _ = U * U * U - 2 * E * U * (Ω - C) := by rw [← hEU]; noncomm_ring
    have h4 : (E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) * U - U * (E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) =
        2 * E * (Ω * Us + Us * Ω) + 2 * E * U * (Ω - C) + 4 * E * Us + 2 * E * U - 4 * E * C * Us := by
      have hOm2U : (Ω * Ω) * U - U * (Ω * Ω) = 2 * (Ω * Us + Us * Ω) + 2 * U * Ω + 2 * Us + U := by
        have hUOm : U * Ω = Ω * U - 2 * Us - U := by rw [hOmU]; abel
        calc (Ω * Ω) * U - U * (Ω * Ω) = Ω * (Ω * U) - (U * Ω) * Ω := by noncomm_ring
          _ = Ω * (U * Ω + 2 * Us + U) - (Ω * U - 2 * Us - U) * Ω := by
              rw [show Ω * (Ω * U) = Ω * (U * Ω + 2 * Us + U) by rw [hOmU], hUOm]
          _ = 2 * (Ω * Us + Us * Ω) + (Ω * U) + U * Ω := by noncomm_ring
          _ = 2 * (Ω * Us + Us * Ω) + (U * Ω + 2 * Us + U) + U * Ω := by rw [hOmU]
          _ = 2 * (Ω * Us + Us * Ω) + 2 * U * Ω + 2 * Us + U := by noncomm_ring
      have hCU_comm : C * (Ω * U) - U * (C * Ω) = 2 * C * Us + C * U := by
        calc C * (Ω * U) - U * (C * Ω) = C * (Ω * U) - (U * C) * Ω := by noncomm_ring
          _ = C * (U * Ω + 2 * Us + U) - (C * U) * Ω := by rw [hOmU, ← hCU]
          _ = 2 * C * Us + C * U := by noncomm_ring
      have hE_pull : ∀ X : DM, (E * X) * U - U * (E * X) = E * (X * U - U * X) := by
        intro X
        calc (E * X) * U - U * (E * X) = E * (X * U) - (U * E) * X := by noncomm_ring
          _ = E * (X * U) - (E * U) * X := by rw [← hEU]
          _ = E * (X * U - U * X) := by noncomm_ring
      rw [hE_pull]
      have hinner : (Ω * Ω - 2 * C * Ω + Ω - 3 * C) * U - U * (Ω * Ω - 2 * C * Ω + Ω - 3 * C) =
          2 * (Ω * Us + Us * Ω) + 2 * U * (Ω - C) + 4 * Us + 2 * U - 4 * C * Us := by
        calc (Ω * Ω - 2 * C * Ω + Ω - 3 * C) * U - U * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)
            = ((Ω * Ω) * U - U * (Ω * Ω)) - 2 * (C * (Ω * U) - U * (C * Ω)) +
                (Ω * U - U * Ω) - 3 * (C * U - U * C) := by noncomm_ring
          _ = (2 * (Ω * Us + Us * Ω) + 2 * U * Ω + 2 * Us + U) -
                2 * (2 * C * Us + C * U) + (2 * Us + U) - 0 := by
                rw [hOm2U, hCU_comm, hOmU, hCU, sub_self, mul_zero]; noncomm_ring
          _ = 2 * (Ω * Us + Us * Ω) + 2 * U * Ω - 2 * (C * U) + 4 * Us + 2 * U - 4 * C * Us := by
                noncomm_ring
          _ = 2 * (Ω * Us + Us * Ω) + 2 * U * (Ω - C) + 4 * Us + 2 * U - 4 * C * Us := by
                rw [hCU]; noncomm_ring
      rw [hinner]; noncomm_ring
    have hEZ_comm : (E * Z) * U = U * (E * Z) := by
      apply sub_eq_zero.mp
      calc (E * Z) * U - U * (E * Z)
          = ((U * U * (Ω + 1)) * U - U * (U * U * (Ω + 1))) -
            ((Us * Us) * U - U * (Us * Us)) +
            ((U * Us) * U - U * (U * Us)) -
            ((E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C)) * U -
              U * (E * (Ω * Ω - 2 * C * Ω + Ω - 3 * C))) := by rw [hEZ_eq]; noncomm_ring
        _ = (2 * U * U * Us + U * U * U) -
            (2 * U * U * Us + 2 * U * U * U - 4 * E * U * (Ω - C) - 4 * E * Us - 2 * E * U -
              2 * E * (Ω * Us + Us * Ω) + 4 * E * C * Us) +
            (U * U * U - 2 * E * U * (Ω - C)) -
            (2 * E * (Ω * Us + Us * Ω) + 2 * E * U * (Ω - C) + 4 * E * Us + 2 * E * U -
              4 * E * C * Us) := by rw [h1, h2, h3, h4]
        _ = 0 := by noncomm_ring
    calc E * (Z * U) = (E * Z) * U := by rw [mul_assoc]
      _ = U * (E * Z) := hEZ_comm
      _ = (U * E) * Z := by rw [mul_assoc]
      _ = (E * U) * Z := by rw [← hEU]
      _ = E * (U * Z) := by rw [mul_assoc]
  have hZV : Z * V = V * Z := by
    have hVdef : V = F * U - U * F := by rw [hUF]; abel
    rw [hVdef]
    exact comm_sub (comm_mul hZF hZU) (comm_mul hZU hZF)
  have hZOm : Z * Ω = Ω * Z := by
    dsimp only [Ω]
    exact comm_add (comm_mul (comm_ofNat Z 2) (comm_add (comm_mul hZE hZF) (comm_mul hZF hZE)))
      (comm_mul hZH hZH)
  have hZUs : Z * Us = Us * Z := by
    dsimp only [Us]
    exact comm_sub (comm_add (comm_mul (comm_mul (comm_ofNat Z 2) hZE) hZV) (comm_mul hZU hZH)) hZU
  have hZs : Z * s = s * Z := by
    dsimp only [s]
    exact comm_mul (comm_inv hZU) hZUs
  have hZA : Z * A = A * Z := by
    dsimp only [A]
    exact comm_add (comm_sub hZOm (comm_mul hZs hZs)) (by simp)
  have hCs : C * s = s * C := by
    dsimp only [s]
    exact comm_mul (comm_inv hCU)
      (comm_sub (comm_add (comm_mul (comm_mul (comm_ofNat C 2) hCE) hCV) (comm_mul hCU hCH)) hCU)
  have hCA : C * A = A * C := by
    dsimp only [A]
    exact comm_add (comm_sub hCOm (comm_mul hCs hCs)) (by simp)
  exact ⟨hU2A, hU_E, hU_H, hU_s, hU_A, hEs, hHs, hEA, hHA, hAs, hZE, hZH, hZU, hZC, hZs, hZA, hCs, hCA⟩

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1.H2 := by
  open OMA.S_mo_365710 OMA.P_mo_365710_R1_H3_R1_H4_R1_H2 in
  intro K _ _ _ DM _ _ E F H U V C
    hCE hCF hCH hCU hCV
    hHE hHF hEF hHU hHV hEU hEV hFU hFV hUV
    L Ω s A Z Q
    hE hU hA hQ hCZ_ind
    qW aL pL
  have : CharZero DM := charZero_of_injective_algebraMap (algebraMap K DM).injective
  have h2ne : (2 : DM) ≠ 0 := two_ne_zero
  obtain ⟨hU2A, hU_E, hU_H, hU_s, hU_A, hEs, hHs, hEA, hHA, hAs,
          hZE, hZH, hZU, hZC, hZs, hZA, hCs, hCA⟩ :=
    w_alg_identities E F H U V C hCE hCF hCH hCU hCV hHE hHF hEF hHU hHV hEU hEV hFU hFV hUV hE hU hQ
  -- Lift evalCZ to φL : L →+* DM
  rcases lift_frac_hom (K := K) C Z hZC.symm hCZ_ind with ⟨φL, hφL_K, hφL_X0, hφL_X1, hφL_comm⟩
  -- Build Sub := Subring.centralizer (Set.range φL) with Algebra L Sub
  let Sub : Subring DM := Subring.centralizer (Set.range φL)
  have hφL_mem : ∀ l : L, φL l ∈ Sub := by
    intro l
    rw [Subring.mem_centralizer_iff]
    rintro _ ⟨l', rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  let φL_sub : L →+* Sub := φL.codRestrict Sub hφL_mem
  let _ : Algebra L Sub :=
    { smul := fun l x => φL_sub l * x
      algebraMap := φL_sub
      commutes' := fun l x => by
        apply Subtype.ext
        change φL l * x.1 = x.1 * φL l
        exact (Subring.mem_centralizer_iff.mp x.2) (φL l) ⟨l, rfl⟩
      smul_def' := fun _ _ => rfl }
  -- Package the 4 Weyl generators into Sub
  let gx0 : Sub := ⟨E, by
    rw [Subring.mem_centralizer_iff]; rintro _ ⟨l, rfl⟩; exact hφL_comm E hCE hZE l⟩
  let gd0 : Sub := ⟨(2 : DM)⁻¹ * H * E⁻¹, by
    rw [Subring.mem_centralizer_iff]; rintro _ ⟨l, rfl⟩
    exact hφL_comm _
      (comm_mul (comm_mul (comm_two_inv C).symm hCH) (comm_inv hCE))
      (comm_mul (comm_mul (comm_two_inv Z).symm hZH) (comm_inv hZE)) l⟩
  let gx1 : Sub := ⟨A, by
    rw [Subring.mem_centralizer_iff]; rintro _ ⟨l, rfl⟩; exact hφL_comm A hCA hZA l⟩
  let gd1 : Sub := ⟨-((2 : DM)⁻¹ * s * A⁻¹), by
    rw [Subring.mem_centralizer_iff]; rintro _ ⟨l, rfl⟩
    exact hφL_comm _
      (comm_neg (comm_mul (comm_mul (comm_two_inv C).symm hCs) (comm_inv hCA)))
      (comm_neg (comm_mul (comm_mul (comm_two_inv Z).symm hZs) (comm_inv hZA))) l⟩
  let genFn : Fin 2 ⊕ Fin 2 → Sub
    | .inl 0 => gx0
    | .inl 1 => gx1
    | .inr 0 => gd0
    | .inr 1 => gd1
  let liftFree : Operators L 2 →ₐ[L] Sub := FreeAlgebra.lift L genFn
  -- Verify the 6 Weyl relations in DM
  have hrel_d0x0 : ((2 : DM)⁻¹ * H * E⁻¹) * E = E * ((2 : DM)⁻¹ * H * E⁻¹) + 1 := by
    have hE2 : E * (2 : DM)⁻¹ = (2 : DM)⁻¹ * E := (comm_two_inv E).symm
    calc ((2 : DM)⁻¹ * H * E⁻¹) * E = (2 : DM)⁻¹ * H * (E⁻¹ * E) := by simp only [mul_assoc]
      _ = (2 : DM)⁻¹ * H := by rw [inv_mul_cancel₀ hE, mul_one]
      _ = (2 : DM)⁻¹ * (E * H + 2 * E) * E⁻¹ := by
          rw [← hHE, mul_assoc (2 : DM)⁻¹, mul_assoc H, mul_inv_cancel₀ hE, mul_one]
      _ = (2 : DM)⁻¹ * E * H * E⁻¹ + ((2 : DM)⁻¹ * 2) * (E * E⁻¹) := by noncomm_ring
      _ = E * ((2 : DM)⁻¹ * H * E⁻¹) + 1 := by
          rw [← hE2, inv_mul_cancel₀ h2ne, mul_inv_cancel₀ hE, mul_one]; simp only [mul_assoc]
  have hrel_d1x1 : (-((2 : DM)⁻¹ * s * A⁻¹)) * A = A * (-((2 : DM)⁻¹ * s * A⁻¹)) + 1 := by
    have hA2 : A * (2 : DM)⁻¹ = (2 : DM)⁻¹ * A := (comm_two_inv A).symm
    have hlhs : (-((2 : DM)⁻¹ * s * A⁻¹)) * A = -((2 : DM)⁻¹ * s) := by
      rw [neg_mul, mul_assoc, inv_mul_cancel₀ hA, mul_one]
    have hrhs : A * (-((2 : DM)⁻¹ * s * A⁻¹)) + 1 = -((2 : DM)⁻¹ * s) := by
      calc A * (-((2 : DM)⁻¹ * s * A⁻¹)) + 1
          = -((A * (2 : DM)⁻¹) * s * A⁻¹) + 1 := by simp only [mul_neg, mul_assoc]
        _ = -((2 : DM)⁻¹ * (A * s) * A⁻¹) + 1 := by rw [hA2]; simp only [mul_assoc]
        _ = -((2 : DM)⁻¹ * (s * A + 2 * A) * A⁻¹) + 1 := by rw [hAs]
        _ = -((2 : DM)⁻¹ * s * (A * A⁻¹) + ((2 : DM)⁻¹ * 2) * (A * A⁻¹)) + 1 := by noncomm_ring
        _ = -((2 : DM)⁻¹ * s + 1) + 1 := by rw [mul_inv_cancel₀ hA, inv_mul_cancel₀ h2ne, mul_one, mul_one]
        _ = -((2 : DM)⁻¹ * s) := by abel
    rw [hlhs, hrhs]
  have hrel_d0x1 : ((2 : DM)⁻¹ * H * E⁻¹) * A = A * ((2 : DM)⁻¹ * H * E⁻¹) :=
    (comm_mul (comm_mul (comm_two_inv A).symm hHA.symm) (comm_inv hEA.symm)).symm
  have hrel_d1x0 : (-((2 : DM)⁻¹ * s * A⁻¹)) * E = E * (-((2 : DM)⁻¹ * s * A⁻¹)) :=
    (comm_neg (comm_mul (comm_mul (comm_two_inv E).symm hEs) (comm_inv hEA))).symm
  have hrel_d0d1 : ((2 : DM)⁻¹ * H * E⁻¹) * (-((2 : DM)⁻¹ * s * A⁻¹)) =
      (-((2 : DM)⁻¹ * s * A⁻¹)) * ((2 : DM)⁻¹ * H * E⁻¹) := by
    have hE_d1 : E * (-((2 : DM)⁻¹ * s * A⁻¹)) = (-((2 : DM)⁻¹ * s * A⁻¹)) * E := hrel_d1x0.symm
    have hH_d1 : H * (-((2 : DM)⁻¹ * s * A⁻¹)) = (-((2 : DM)⁻¹ * s * A⁻¹)) * H :=
      comm_neg (comm_mul (comm_mul (comm_two_inv H).symm hHs) (comm_inv hHA))
    exact (comm_mul (comm_mul (comm_two_inv _).symm hH_d1.symm) (comm_inv hE_d1.symm)).symm
  -- Check that WeylRel lies in ker liftFree
  have hker : ringConGen (WeylRel L 2) ≤ RingCon.ker liftFree.toRingHom := by
    rw [RingCon.ringConGen_le]
    intro a b hr
    change liftFree a = liftFree b
    cases hr with
    | positions i j =>
      rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      apply Subtype.ext
      fin_cases i <;> fin_cases j
      · rfl
      · exact hEA
      · exact hEA.symm
      · rfl
    | derivatives i j =>
      rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      apply Subtype.ext
      fin_cases i <;> fin_cases j
      · rfl
      · exact hrel_d0d1
      · exact hrel_d0d1.symm
      · rfl
    | mixed i j =>
      fin_cases i <;> fin_cases j <;> apply Subtype.ext
      · rw [if_pos rfl, map_mul, map_add, map_mul, map_one,
            FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact hrel_d0x0
      · rw [if_neg (by decide), add_zero, map_mul, map_mul,
            FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact hrel_d0x1
      · rw [if_neg (by decide), add_zero, map_mul, map_mul,
            FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact hrel_d1x0
      · rw [if_pos rfl, map_mul, map_add, map_mul, map_one,
            FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact hrel_d1x1
  let Φsub : WeylAlgebra L 2 →+* Sub := (ringConGen (WeylRel L 2)).lift liftFree.toRingHom hker
  let Φ : WeylAlgebra L 2 →+* DM := Sub.subtype.comp Φsub
  have hΦ_mk : ∀ p : Operators L 2, Φ (qW p) = (liftFree p).1 := fun _ => rfl
  have hΦ_aL : ∀ l : L, Φ (aL l) = φL l := by
    intro l
    have h1 : aL l = qW (algebraMap L (Operators L 2) l) := rfl
    rw [h1, hΦ_mk, liftFree.commutes]
    rfl
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hU2A, hU_E, hU_H, hU_s, hU_A⟩
  · intro k; rw [hΦ_aL, hφL_K]
  · rw [hΦ_aL, hφL_X0]
  · rw [hΦ_aL, hφL_X1]
  · rw [hΦ_mk, FreeAlgebra.lift_ι_apply]
  · rw [hΦ_mk, FreeAlgebra.lift_ι_apply]
  · rw [hΦ_mk, FreeAlgebra.lift_ι_apply]
  · rw [hΦ_mk, FreeAlgebra.lift_ι_apply]
  · intro l
    rw [hΦ_aL, mul_assoc, hφL_comm U hCU hZU l, ← mul_assoc, inv_mul_cancel₀ hU, one_mul]

