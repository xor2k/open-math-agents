import OMAReductions.R_oeis_a280443_R1
import Mathlib

/-!
The signed Euler numbers are approximated by alternating power sums over odd
residues. The corresponding products of linear power series approximate the
coefficients of the exponential to arbitrary precision at an odd prime.
-/

open scoped BigOperators PowerSeries
open Finset PowerSeries

namespace A280443

noncomputable section

private def binSum {R : Type*} [CommSemiring R] (n : ℕ) (u : ℕ → R) : R :=
  ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : R) * u k

private lemma sum_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ k ∈ range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ac_rfl

private lemma even_binomial (x : ℤ) (n : ℕ) :
    (x + 1) ^ (2 * n) + (x - 1) ^ (2 * n) =
      2 * binSum n (fun k => x ^ (2 * k)) := by
  rw [add_pow, sub_pow, ← sum_add_distrib, binSum, mul_sum,
    sum_range_succ, sum_range_succ, sum_pairs]
  congr 1
  · apply sum_congr rfl
    intro k hk
    simp [show 2 * k + 2 * n = 2 * (k + n) by ring,
      show 2 * k + 1 + 2 * n = 2 * (k + n) + 1 by ring, pow_add, pow_mul]
    ring
  · simp [show 2 * n + 2 * n = 2 * (2 * n) by ring, pow_mul]
    ring

-- The correction term makes the zeroth moment equal to one.
private def moment (T k : ℕ) : ℤ :=
  2 * (∑ j ∈ range T, (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) ^ (2 * k)) +
    if k = 0 then (-1 : ℤ) ^ T else 0

@[simp] private lemma moment_zero (T : ℕ) : moment T 0 = 1 := by
  induction T with
  | zero => simp [moment]
  | succ T ih =>
    simp only [moment, mul_zero, pow_zero, mul_one, if_true] at ih
    simp only [moment, mul_zero, pow_zero, mul_one, if_true, sum_range_succ, pow_succ (-1 : ℤ) T]
    linarith

-- The even binomial expansion makes the alternating moment sum telescope.
private lemma binSum_moment (T n : ℕ) (hn : 0 < n) :
    binSum n (moment T) = (-1 : ℤ) ^ T * (1 - (2 * (T : ℤ)) ^ (2 * n)) := by
  induction T with
  | zero =>
    simp only [binSum, moment, range_zero, sum_empty, mul_zero, pow_zero, zero_add,
      Nat.cast_zero, one_mul, zero_pow (show 2 * n ≠ 0 by omega), sub_zero]
    rw [sum_eq_single 0]
    · simp
    · intro k hk hkn
      simp [hkn]
    · simp
  | succ T ih =>
    have step : ∀ k, moment (T + 1) k = moment T k +
        (-1 : ℤ) ^ T * (2 * (2 * (T : ℤ) + 1) ^ (2 * k) - if k = 0 then 2 else 0) := by
      intro k
      by_cases hk : k = 0
      · subst k
        simp
      simp only [moment, hk, if_false, add_zero, sub_zero, sum_range_succ]
      ring
    have hc : (∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) *
        (if k = 0 then 2 else 0)) = 2 := by
      rw [sum_eq_single 0] <;> simp +contextual
    have hsplit : binSum n (moment (T + 1)) = binSum n (moment T) +
        (-1 : ℤ) ^ T * (2 * binSum n (fun k => (2 * (T : ℤ) + 1) ^ (2 * k)) - 2) := by
      simp_rw [binSum, step, mul_add, sum_add_distrib]
      congr 1
      calc
        _ = ∑ k ∈ range (n + 1), (-1 : ℤ) ^ T *
              (2 * (((2 * n).choose (2 * k) : ℤ) * (2 * (T : ℤ) + 1) ^ (2 * k)) -
                ((2 * n).choose (2 * k) : ℤ) * (if k = 0 then 2 else 0)) := by
                  apply sum_congr rfl
                  intro k _
                  ring
        _ = _ := by rw [← mul_sum, sum_sub_distrib, ← mul_sum, hc]
    rw [hsplit, ih, ← even_binomial, pow_succ]
    have h₁ : 2 * (T : ℤ) + 1 + 1 = 2 * ((T + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h₁, add_sub_cancel_right]
    ring

private lemma moments_congr (e : ℕ → ℤ) (h0 : e 0 = 1)
    (he : ∀ n, 0 < n → binSum n e = 0) (T : ℕ) :
    ∀ k, ((2 * T + 1 : ℕ) : ℤ) ∣ e k - moment T k := by
  let M := 2 * T + 1
  have hzero : (2 * (T : ZMod M) + 1) = 0 := by
    simpa only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      ZMod.natCast_self M
  have hroot : 2 * (T : ZMod M) = -1 := by
    linear_combination hzero
  have hm : ∀ n, 0 < n → binSum n (fun k => (moment T k : ZMod M)) = 0 := by
    intro n hn
    have h := congrArg (Int.castRingHom (ZMod M)) (binSum_moment T n hn)
    simpa [binSum, hroot, pow_mul] using h
  intro k
  change (M : ℤ) ∣ e k - moment T k
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [h0]
    | succ k =>
      have h := congrArg (Int.castRingHom (ZMod M)) (he (k + 1) (by omega))
      have h' := hm (k + 1) (by omega)
      simp only [binSum, map_sum, map_mul, map_natCast, map_zero] at h
      simp only [Int.coe_castRingHom, sum_range_succ _ (k + 1), Nat.choose_self,
        Nat.cast_one, one_mul, binSum] at h h'
      have hs : (∑ i ∈ range (k + 1), ((2 * (k + 1)).choose (2 * i) : ZMod M) *
          (e i : ZMod M)) =
          ∑ i ∈ range (k + 1), ((2 * (k + 1)).choose (2 * i) : ZMod M) *
          (moment T i : ZMod M) := by
        apply sum_congr rfl
        intro i hi
        rw [ih i (mem_range.mp hi)]
      rw [hs] at h
      exact add_left_cancel (h.trans h'.symm)

private lemma euler_integral (E : ℕ → ℚ) (h0 : E 0 = 1)
    (hE : ∀ n, 0 < n → binSum n E = 0) : ∃ e : ℕ → ℤ, ∀ n, E n = (e n : ℚ) := by
  have h : ∀ n, ∃ z : ℤ, E n = (z : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact ⟨1, by simpa using h0⟩
      | succ n =>
        choose z hz using fun i : Fin (n + 1) => ih i i.isLt
        let w (i : ℕ) : ℤ := if hi : i < n + 1 then z ⟨i, hi⟩ else 0
        have hrec := hE (n + 1) (by omega)
        simp only [binSum, sum_range_succ _ (n + 1), Nat.choose_self, Nat.cast_one,
          one_mul] at hrec
        refine ⟨-(∑ k ∈ range (n + 1), ((2 * (n + 1)).choose (2 * k) : ℤ) * w k), ?_⟩
        push_cast
        rw [eq_neg_iff_add_eq_zero, add_comm]
        convert hrec using 2
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        simp only [w, dif_pos hi']
        rw [hz ⟨i, hi'⟩]
  choose e he using h
  exact ⟨e, he⟩

section Products

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma geom_mul_linear (a : R) :
    (mk (fun n => (-a) ^ n) : R⟦X⟧) * (1 + C a * X) = 1 := by
  have h := congrArg (rescale (-a)) (mk_one_mul_one_sub_eq_one R)
  have hgeom : rescale (-a) (mk 1) = mk (fun n => (-a) ^ n) := by
    ext n
    simp [coeff_rescale]
  rwa [map_mul, hgeom, map_sub, map_one, rescale_X, map_neg, neg_mul, sub_neg_eq_add] at h

private def linearUnit (a : R) : (R⟦X⟧)ˣ where
  val := 1 + C a * X
  inv := mk fun n => (-a) ^ n
  val_inv := by rw [mul_comm]; exact geom_mul_linear a
  inv_val := geom_mul_linear a

@[simp] private lemma val_linearUnit (a : R) :
    (↑(linearUnit a) : R⟦X⟧) = 1 + C a * X := rfl

@[simp] private lemma val_inv_linearUnit (a : R) :
    (↑((linearUnit a)⁻¹) : R⟦X⟧) = mk (fun n => (-a) ^ n) := rfl

private def oddSquare (R : Type*) [CommRing R] (j : ℕ) : R :=
  ((2 * j + 1 : ℕ) : R) ^ 2

private def signedUnit (R : Type*) [CommRing R] (j : ℕ) : (R⟦X⟧)ˣ :=
  if j % 2 = 1 then linearUnit (oddSquare R j) else (linearUnit (oddSquare R j))⁻¹

private def product (R : Type*) [CommRing R] (T : ℕ) : (R⟦X⟧)ˣ :=
  ∏ j ∈ range T, signedUnit R j

private lemma map_linearUnit (f : R →+* S) (a : R) :
    Units.map (PowerSeries.map f : R⟦X⟧ →+* S⟦X⟧).toMonoidHom (linearUnit a) =
      linearUnit (f a) := by
  apply Units.ext
  change PowerSeries.map f (1 + C a * X) = 1 + C (f a) * X
  simp

private lemma map_product (f : R →+* S) (T : ℕ) :
    PowerSeries.map f (↑(product R T) : R⟦X⟧) = (↑(product S T) : S⟦X⟧) := by
  have h : (Units.map (PowerSeries.map f).toMonoidHom) (product R T) = product S T := by
    rw [product, product, map_prod]
    apply prod_congr rfl
    intro j _
    by_cases hj : j % 2 = 1
    · rw [signedUnit, signedUnit, if_pos hj, if_pos hj, map_linearUnit]
      simp only [oddSquare, map_pow, map_natCast]
    · rw [signedUnit, signedUnit, if_neg hj, if_neg hj, map_inv, map_linearUnit]
      simp only [oddSquare, map_pow, map_natCast]
  exact congrArg Units.val h

private def logDer (u : (R⟦X⟧)ˣ) : R⟦X⟧ :=
  (d⁄dX R) (u : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧)

private lemma derivative_unit (u : (R⟦X⟧)ˣ) :
    (d⁄dX R) (u : R⟦X⟧) = logDer u * (u : R⟦X⟧) := by
  simp [logDer, mul_assoc]

private lemma logDer_mul (u v : (R⟦X⟧)ˣ) : logDer (u * v) = logDer u + logDer v := by
  simp only [logDer, Units.val_mul, Derivation.leibniz, smul_eq_mul, mul_inv_rev, add_mul]
  have h₁ : (↑u : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧) = 1 := u.val_inv
  have h₂ : (↑v : R⟦X⟧) * (↑v⁻¹ : R⟦X⟧) = 1 := v.val_inv
  calc
    _ = ((↑u : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧)) * (d⁄dX R) (v : R⟦X⟧) * (↑v⁻¹ : R⟦X⟧) +
        ((↑v : R⟦X⟧) * (↑v⁻¹ : R⟦X⟧)) * (d⁄dX R) (u : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧) := by
          ring
    _ = _ := by rw [h₁, h₂]; simp [add_comm]

private lemma logDer_inv (u : (R⟦X⟧)ˣ) : logDer u⁻¹ = -logDer u := by
  have h := logDer_mul u u⁻¹
  rw [mul_inv_cancel] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h]
  simp [logDer]

private lemma logDer_prod (s : Finset ℕ) (u : ℕ → (R⟦X⟧)ˣ) :
    logDer (∏ j ∈ s, u j) = ∑ j ∈ s, logDer (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDer]
  | insert j s hj ih => rw [prod_insert hj, logDer_mul, ih, sum_insert hj]

private lemma constant_product (T : ℕ) :
    PowerSeries.constantCoeff (↑(product R T) : R⟦X⟧) = 1 := by
  induction T with
  | zero => simp [product]
  | succ T ih =>
    rw [product, prod_range_succ, Units.val_mul, map_mul, ← product, ih, one_mul]
    by_cases hj : T % 2 = 1
    · simp [signedUnit, hj]
    · simp [signedUnit, hj, ← coeff_zero_eq_constantCoeff_apply]

private lemma coeff_logDer_linear (a : ℤ) (n : ℕ) :
    coeff n (logDer (linearUnit a)) = (-1 : ℤ) ^ n * a ^ (n + 1) := by
  have hD : (d⁄dX ℤ) (1 + C a * X) = C a := by
    simp [Derivation.leibniz, smul_eq_mul]
  rw [logDer, val_linearUnit, val_inv_linearUnit, hD, coeff_C_mul, coeff_mk, neg_pow, pow_succ]
  ring

private lemma coeff_logDer_signed (j n : ℕ) :
    coeff n (logDer (signedUnit ℤ j)) =
      (-1 : ℤ) ^ (n + 1) * ((-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) ^ (2 * (n + 1))) := by
  by_cases hj : j % 2 = 1
  · have ho : Odd j := Nat.odd_iff.mpr hj
    simp [signedUnit, hj, coeff_logDer_linear, oddSquare, ← pow_mul, ho.neg_one_pow,
      pow_succ (-1 : ℤ) n]
  · have he : Even j := Nat.even_iff.mpr (by omega)
    simp [signedUnit, hj, logDer_inv, coeff_logDer_linear, oddSquare, ← pow_mul,
      he.neg_one_pow, pow_succ (-1 : ℤ) n]

private lemma coeff_logDer_product (T n : ℕ) :
    (2 : ℤ) * coeff n (logDer (product ℤ T)) = (-1 : ℤ) ^ (n + 1) * moment T (n + 1) := by
  simp only [product, logDer_prod, map_sum, coeff_logDer_signed, ← mul_sum, moment,
    Nat.succ_ne_zero, if_false, add_zero]
  ring

private lemma product_recurrence (T n : ℕ) :
    let b (i : ℕ) := coeff i (↑(product ℤ T) : ℤ⟦X⟧)
    (n + 1 : ℚ) * (b (n + 1) : ℚ) =
      ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (k + 1) * (moment T (k + 1) : ℚ) / 2) *
        (b (n - k) : ℚ) := by
  dsimp only
  have h := congrArg (coeff n) (derivative_unit (product ℤ T))
  simp only [coeff_derivative, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hz := congrArg (fun x : ℤ => (x : ℚ)) h
  push_cast at hz
  rw [mul_comm] at hz
  rw [hz]
  apply sum_congr rfl
  intro k _
  have hk := congrArg (fun x : ℤ => (x : ℚ)) (coeff_logDer_product T k)
  push_cast at hk
  rw [show ((coeff k (logDer (product ℤ T)) : ℤ) : ℚ) =
      (-1 : ℚ) ^ (k + 1) * (moment T (k + 1) : ℚ) / 2 by
    apply (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).2
    simpa [mul_comm] using hk]

end Products

section Congruence

-- The ring of rationals integral at a prime, as in oeis-a176827.
private def localR (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  zero_mem' := by simpa using hp.out.not_dvd_one
  one_mem' := by simpa using hp.out.not_dvd_one
  add_mem' := by
    intro a b ha hb hab
    exact hp.out.not_dvd_mul ha hb (hab.trans (Rat.add_den_dvd a b))
  mul_mem' := by
    intro a b ha hb hab
    exact hp.out.not_dvd_mul ha hb (hab.trans (Rat.mul_den_dvd a b))
  neg_mem' := by intro a ha; simpa using ha

private lemma local_inv_nat (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : ¬ p ∣ n) :
    (n : ℚ)⁻¹ ∈ localR p := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  change ¬ p ∣ ((n : ℚ)⁻¹).den
  simpa [hn0] using hn

-- The factorial absorbs the divisions by the recurrence indices.
private lemma factorial_agreement (p M : ℕ) [Fact p.Prime] {c b A B : ℕ → ℚ}
    (h0 : c 0 = b 0) (hA : ∀ k, A k ∈ localR p) (hb : ∀ k, b k ∈ localR p)
    (hAB : ∀ k, (A k - B k) / (M : ℚ) ∈ localR p)
    (hc : ∀ n : ℕ, (n + 1 : ℚ) * c (n + 1) =
      ∑ k ∈ range (n + 1), A k * c (n - k))
    (hd : ∀ n : ℕ, (n + 1 : ℚ) * b (n + 1) =
      ∑ k ∈ range (n + 1), B k * b (n - k)) :
    ∀ n, (n.factorial : ℚ) * (c n - b n) / (M : ℚ) ∈ localR p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h0]
    | succ n =>
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm ((n : ℚ) + 1),
        mul_assoc, mul_sub ((n : ℚ) + 1), hc, hd, ← sum_sub_distrib, mul_sum, sum_div]
      apply (localR p).sum_mem
      intro k _
      obtain ⟨r, hr⟩ := Nat.factorial_dvd_factorial (Nat.sub_le n k)
      have hr' : (n.factorial : ℚ) = ((n - k).factorial : ℚ) * (r : ℚ) := by
        exact_mod_cast hr
      have hf := ih (n - k) (by omega)
      have he :
          (n.factorial : ℚ) * (A k * c (n - k) - B k * b (n - k)) / (M : ℚ) =
            (r : ℚ) * A k * (((n - k).factorial : ℚ) * (c (n - k) - b (n - k)) / (M : ℚ)) +
              (n.factorial : ℚ) * b (n - k) * ((A k - B k) / (M : ℚ)) := by
        conv_lhs => rw [hr']
        conv_rhs => rw [hr']
        ring
      rw [he]
      exact (localR p).add_mem ((localR p).mul_mem
        ((localR p).mul_mem (natCast_mem _ _) (hA k)) hf)
        ((localR p).mul_mem ((localR p).mul_mem (natCast_mem _ _) (hb _)) (hAB k))

private lemma numerator_congr (p : ℕ) [hp : Fact p.Prime] (q r : ℚ) (b : ℤ)
    (hr : r ∈ localR p) (hq : q = (b : ℚ) + (p : ℚ) * r) :
    ((p : ℤ) ∣ q.num) ↔ (b : ZMod p) = 0 := by
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hfrac : q = Rat.divInt (b * (r.den : ℤ) + (p : ℤ) * r.num) (r.den : ℤ) := by
    rw [hq, Rat.divInt_eq_div]
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hd, mul_div_assoc, Rat.num_div_den]
  obtain ⟨a, ha, had⟩ := Rat.num_den_mk (by exact_mod_cast r.den_ne_zero) hfrac
  change ¬ p ∣ r.den at hr
  have hden : (r.den : ZMod p) ≠ 0 := fun h => hr ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hden' : (r.den : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) had
  have hcast : (b : ZMod p) * (r.den : ZMod p) = (a : ZMod p) * (q.num : ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) ha
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    exact hden (by simp [hden', h])
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [hden, ha0] using (congrArg (fun z : ZMod p => z = 0) hcast).symm

private lemma c_recurrence (E c : ℕ → ℚ)
    (hc : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * c n = ∑ k ∈ Icc 1 n,
        (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k)) (n : ℕ) :
    (n + 1 : ℚ) * c (n + 1) =
      ∑ k ∈ range (n + 1), ((-1 : ℚ) ^ (k + 1) * E (k + 1) / 2) * c (n - k) := by
  have h := hc (n + 1) (by omega)
  rw [Nat.cast_succ] at h
  have hI : Icc 1 (n + 1) = Ico 1 (n + 1 + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [h, hI, Finset.sum_Ico_eq_sum_range]
  simp only [show n + 1 + 1 - 1 = n + 1 by omega]
  apply sum_congr rfl
  intro k _
  rw [show n + 1 - (1 + k) = n - k by omega, Nat.add_comm 1 k]
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

end Congruence

section Reduction

private lemma signed_shift (p : ℕ) (hodd : Odd p) (j : ℕ) :
    signedUnit (ZMod p) (j + p) = (signedUnit (ZMod p) j)⁻¹ := by
  have hp := Nat.odd_iff.mp hodd
  have hs : oddSquare (ZMod p) (j + p) = oddSquare (ZMod p) j := by
    simp [oddSquare, Nat.cast_add]
  by_cases hj : j % 2 = 1
  · have hj' : ¬ (j + p) % 2 = 1 := by omega
    simp [signedUnit, hj, hj', hs]
  · have hj' : (j + p) % 2 = 1 := by omega
    simp [signedUnit, hj, hj', hs]

-- Each block of length 2p consists of p factors followed by their inverses.
private lemma signed_block (p : ℕ) (hodd : Odd p) (m : ℕ) :
    ∏ j ∈ range (2 * p), signedUnit (ZMod p) (m + j) = 1 := by
  rw [two_mul, prod_range_add]
  have h : ∀ j, m + (p + j) = (m + j) + p := by omega
  simp_rw [h, signed_shift p hodd, prod_inv_distrib, mul_inv_cancel]

private lemma product_period (p : ℕ) (hodd : Odd p) (t b : ℕ) :
    product (ZMod p) (t + 2 * p * b) = product (ZMod p) t := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show t + 2 * p * (b + 1) = (t + 2 * p * b) + 2 * p by ring, product,
      prod_range_add, signed_block p hodd, mul_one, ← product, ih]

private def linearPoly {R : Type*} [CommRing R] (a : R) : Polynomial R :=
  1 + Polynomial.C a * Polynomial.X

private def numerator (R : Type*) [CommRing R] (t : ℕ) : Polynomial R :=
  ∏ j ∈ (range t).filter (fun j => j % 2 = 1), linearPoly (oddSquare R j) ^ 2

private lemma product_relation (R : Type*) [CommRing R] (t : ℕ) :
    (↑(product R t) : R⟦X⟧) *
        (↑(∏ j ∈ range t, linearPoly (oddSquare R j)) : R⟦X⟧) =
      (↑(numerator R t) : R⟦X⟧) := by
  change Units.coeHom _ (product R t) *
      Polynomial.coeToPowerSeries.ringHom (∏ j ∈ range t, linearPoly (oddSquare R j)) =
    Polynomial.coeToPowerSeries.ringHom (numerator R t)
  rw [product, numerator, map_prod, map_prod, map_prod, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have h : Polynomial.coeToPowerSeries.ringHom (linearPoly (oddSquare R j)) =
      (↑(linearUnit (oddSquare R j)) : R⟦X⟧) := by
    simp [linearPoly]
  by_cases hj : j % 2 = 1
  · rw [if_pos hj, map_pow, h, signedUnit, if_pos hj, Units.coeHom_apply, pow_two]
  · rw [if_neg hj, signedUnit, if_neg hj, Units.coeHom_apply, h]
    exact (linearUnit (oddSquare R j)).inv_val

private lemma odd_residue_ne_zero (p t : ℕ) (hpt : p = 2 * t + 1)
    {j : ℕ} (hj : j < t) : ((2 * j + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hl := Nat.le_of_dvd (by omega) hd
  omega

private lemma odd_squares_injective (p t : ℕ) [Fact p.Prime] (hpt : p = 2 * t + 1)
    (ht : 0 < t) : Function.Injective (fun j : Fin t => oddSquare (ZMod p) j) := by
  intro i j h
  dsimp only [oddSquare] at h
  let a := ((2 * (i : ℕ) + 1 : ℕ) : ZMod p)
  let b := ((2 * (j : ℕ) + 1 : ℕ) : ZMod p)
  have he : (a - b) * (a + b) = 0 := by linear_combination h
  have hi : 2 * (i : ℕ) + 1 < p := by have := i.isLt; omega
  have hj : 2 * (j : ℕ) + 1 < p := by have := j.isLt; omega
  rcases mul_eq_zero.mp he with he | he
  · have hv := congrArg ZMod.val (sub_eq_zero.mp he)
    dsimp only [a, b] at hv
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
    exact Fin.ext (by omega)
  · have hp2 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hh := Nat.le_of_dvd (by decide : 0 < 2)
        ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
      omega
    have hsum : (2 : ZMod p) * (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ZMod p) = 0 := by
      dsimp only [a, b] at he
      push_cast at he ⊢
      linear_combination he
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hsum).resolve_left hp2)
    have hl := Nat.le_of_dvd (by omega) hd
    have := i.isLt
    have := j.isLt
    omega

private lemma product_denominator (p t : ℕ) [Fact p.Prime] (hpt : p = 2 * t + 1)
    (ht : 0 < t) :
    (∏ j ∈ range t, linearPoly (oddSquare (ZMod p) j)) =
      1 - Polynomial.C ((-1 : ZMod p) ^ t) * Polynomial.X ^ t := by
  let P := ∏ j ∈ range t, linearPoly (oddSquare (ZMod p) j)
  let B : Polynomial (ZMod p) := 1 - Polynomial.C ((-1 : ZMod p) ^ t) * Polynomial.X ^ t
  change P = B
  let root : Option (Fin t) → ZMod p
    | none => 0
    | some j => -(oddSquare (ZMod p) j)⁻¹
  have hn : ∀ j : Fin t, oddSquare (ZMod p) j ≠ 0 :=
    fun j => pow_ne_zero _ (odd_residue_ne_zero p t hpt j.isLt)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P B (f := root)
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => simp [root, hn] at hij
    | some i =>
      cases j with
      | none => simp [root, hn] at hij
      | some j =>
        change -(oddSquare (ZMod p) i)⁻¹ = -(oddSquare (ZMod p) j)⁻¹ at hij
        exact congrArg some (odd_squares_injective p t hpt ht (inv_injective (neg_injective hij)))
  · intro i
    cases i with
    | none => simp [root, P, B, linearPoly, Polynomial.eval_prod, zero_pow ht.ne']
    | some i =>
      dsimp only [root]
      let z := oddSquare (ZMod p) i
      change P.eval (-z⁻¹) = B.eval (-z⁻¹)
      have hP : P.eval (-z⁻¹) = 0 := by
        dsimp only [P]
        rw [Polynomial.eval_prod]
        apply Finset.prod_eq_zero (mem_range.mpr i.isLt)
        simp [linearPoly, z, hn i]
      have hpow : z ^ t = 1 := by
        dsimp only [z, oddSquare]
        rw [← pow_mul, ← show p - 1 = 2 * t by omega]
        exact ZMod.pow_card_sub_one_eq_one (odd_residue_ne_zero p t hpt i.isLt)
      rw [hP]
      simp only [B, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [neg_pow (z⁻¹), inv_pow, hpow, inv_one, mul_one, ← mul_pow]
      simp
  · have hP : P.natDegree ≤ t := by
      apply (Polynomial.natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ j ∈ range t, 1 := by
          apply sum_le_sum
          intro j _
          unfold linearPoly
          exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
            (by simpa only [pow_one] using
              Polynomial.natDegree_C_mul_X_pow_le (oddSquare (ZMod p) j) 1))
        _ = t := by simp
    have hB : B.natDegree ≤ t := by
      dsimp only [B]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_C_mul_X_pow_le _ _))
    simpa using Nat.lt_succ_of_le (max_le hP hB)

private lemma geometric_coeff {R : Type*} [CommRing R] (a : R) {t : ℕ}
    (ht : 0 < t) (f : R⟦X⟧) (q : Polynomial R)
    (h : (1 - C a * X ^ t) * f = (q : R⟦X⟧)) (n : ℕ) :
    coeff n f = ∑ i ∈ range (n / t + 1), a ^ i * q.coeff (n - i * t) := by
  have hrec (m : ℕ) : coeff m f =
      q.coeff m + a * (if t ≤ m then coeff (m - t) f else 0) := by
    have hh := congrArg (coeff m) h
    simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul',
      Polynomial.coeff_coe] at hh
    exact sub_eq_iff_eq_add.mp hh
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases htn : t ≤ n
    · have hdiv : n / t = (n - t) / t + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel htn]
        rw [Nat.add_div_of_dvd_left (dvd_refl _), Nat.div_self ht]
      rw [hrec, if_pos htn, ih (n - t) (by omega), mul_sum, add_comm (q.coeff n)]
      conv_rhs => rw [hdiv, sum_range_succ']
      simp only [pow_zero, one_mul, zero_mul, Nat.sub_zero]
      congr 1
      apply sum_congr rfl
      intro i _
      simp only [pow_succ', Nat.add_mul, one_mul, Nat.sub_sub, add_comm, mul_assoc]
    · have hdiv : n / t = 0 := Nat.div_eq_of_lt (by omega)
      simp [hrec, htn, hdiv]

end Reduction

private lemma product_congr_c (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p)
    (E c : ℕ → ℚ) (e : ℕ → ℤ) (hcast : ∀ i, E i = (e i : ℚ))
    (he0 : e 0 = 1) (he : ∀ n, 0 < n → binSum n e = 0) (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * c n = ∑ k ∈ Icc 1 n,
        (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k))
    (n T v u : ℕ) (hfac : n.factorial = p ^ v * u) (hu : ¬ p ∣ u)
    (hM : 2 * T + 1 = p * (p ^ v) ^ 2) :
    ((p : ℤ) ∣ (c n).num) ↔ ((coeff n (↑(product ℤ T) : ℤ⟦X⟧) : ℤ) : ZMod p) = 0 := by
  let M := 2 * T + 1
  let b (i : ℕ) : ℤ := coeff i (↑(product ℤ T) : ℤ⟦X⟧)
  let A (k : ℕ) : ℚ := (-1 : ℚ) ^ (k + 1) * (e (k + 1) : ℚ) / 2
  let B (k : ℕ) : ℚ := (-1 : ℚ) ^ (k + 1) * (moment T (k + 1) : ℚ) / 2
  have hM0 : (M : ℚ) ≠ 0 := by dsimp [M]; positivity
  have inv2 : (2 : ℚ)⁻¹ ∈ localR p := by
    apply local_inv_nat p (n := 2)
    intro h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hA (k : ℕ) : A k ∈ localR p := by
    dsimp only [A]
    rw [div_eq_mul_inv]
    exact (localR p).mul_mem
      ((localR p).mul_mem ((localR p).pow_mem ((localR p).neg_mem (one_mem _)) _)
        (intCast_mem _ _)) inv2
  have hAB (k : ℕ) : (A k - B k) / (M : ℚ) ∈ localR p := by
    obtain ⟨z, hz⟩ := moments_congr e he0 he T (k + 1)
    have hz' : (e (k + 1) : ℚ) - (moment T (k + 1) : ℚ) = (M : ℚ) * (z : ℚ) := by
      exact_mod_cast hz
    have h : (A k - B k) / (M : ℚ) = (-1 : ℚ) ^ (k + 1) * (z : ℚ) * (2 : ℚ)⁻¹ := by
      dsimp only [A, B]
      rw [← sub_div, ← mul_sub, hz']
      field_simp
    rw [h]
    exact (localR p).mul_mem ((localR p).mul_mem
      ((localR p).pow_mem ((localR p).neg_mem (one_mem _)) _) (intCast_mem _ _)) inv2
  have hb0 : c 0 = (b 0 : ℚ) := by
    simp [hc0, b, coeff_zero_eq_constantCoeff_apply, constant_product]
  have hc' (i : ℕ) : (i + 1 : ℚ) * c (i + 1) =
      ∑ k ∈ range (i + 1), A k * c (i - k) := by
    simpa only [A, hcast] using c_recurrence E c hc i
  have hprec := factorial_agreement p M hb0 hA (fun k => intCast_mem _ (b k)) hAB
    hc' (product_recurrence T) n
  let r : ℚ := (p : ℚ) ^ v * (u : ℚ)⁻¹ *
    ((n.factorial : ℚ) * (c n - (b n : ℚ)) / (M : ℚ))
  have hr : r ∈ localR p :=
    (localR p).mul_mem
      ((localR p).mul_mem ((localR p).pow_mem (natCast_mem _ _) _) (local_inv_nat p hu)) hprec
  have hq : c n = (b n : ℚ) + (p : ℚ) * r := by
    dsimp only [r]
    have hM' : (M : ℚ) = (p : ℚ) * ((p : ℚ) ^ v) ^ 2 := by exact_mod_cast hM
    have hfac' : (n.factorial : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hfac
    have hu0 : (u : ℚ) ≠ 0 := by
      exact_mod_cast (show u ≠ 0 from fun h => hu (h ▸ dvd_zero p))
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [hM', hfac']
    field_simp
    ring
  exact numerator_congr p (c n) r (b n) hr hq

private theorem solution : OMA.R_oeis_a280443_R1.H1 := by
  intro E c hE0 hE hc0 hc p n hp hodd _
  let _ : Fact p.Prime := ⟨hp⟩
  let t := (p - 1) / 2
  have hodd' := Nat.odd_iff.mp hodd
  have hp2 := hp.two_le
  have hpt : p = 2 * t + 1 := by dsimp [t]; omega
  have ht : 0 < t := by omega
  obtain ⟨e, hcast⟩ := euler_integral E hE0 hE
  have he0 : e 0 = 1 := by exact_mod_cast ((hcast 0).symm.trans hE0)
  have he (k : ℕ) (hk : 0 < k) : binSum k e = 0 := by
    have h := hE k hk
    simp_rw [hcast] at h
    unfold binSum
    exact_mod_cast h
  obtain ⟨v, u, hu, hfac⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero n) p hp.ne_one
  obtain ⟨w, hw⟩ := hodd.pow (n := v)
  -- The odd square raises the modulus while adding only whole blocks of factors.
  let T := t + 2 * p * (w * (w + 1))
  have hM : 2 * T + 1 = p * (p ^ v) ^ 2 := by
    calc
      2 * T + 1 = (2 * t + 1) + 4 * p * (w * (w + 1)) := by dsimp [T]; ring
      _ = p * (p ^ v) ^ 2 := by rw [← hpt, hw]; ring
  have hcmod := product_congr_c p (by omega) E c e hcast he0 he hc0 hc n T v u hfac hu hM
  have hmap := congrArg (coeff n) (map_product (Int.castRingHom (ZMod p)) T)
  rw [coeff_map] at hmap
  change ((coeff n (↑(product ℤ T) : ℤ⟦X⟧) : ℤ) : ZMod p) =
    coeff n (↑(product (ZMod p) T) : (ZMod p)⟦X⟧) at hmap
  rw [show T = t + 2 * p * (w * (w + 1)) by rfl, product_period p hodd] at hmap
  have hrel := product_relation (ZMod p) t
  rw [product_denominator p t hpt ht, mul_comm] at hrel
  have hrel' : (1 - C ((-1 : ZMod p) ^ t) * X ^ t) *
      (↑(product (ZMod p) t) : (ZMod p)⟦X⟧) = (↑(numerator (ZMod p) t) : (ZMod p)⟦X⟧) := by
    simpa only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow] using hrel
  have hcoeff := geometric_coeff ((-1 : ZMod p) ^ t) ht _ _ hrel' n
  rw [hmap, hcoeff] at hcmod
  exact hcmod

end
end A280443

theorem OMA.solution : OMA.R_oeis_a280443_R1.H1 := A280443.solution
