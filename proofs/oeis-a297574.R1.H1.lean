import OMAReductions.R_oeis_a297574_R1
import Mathlib

namespace OMA.OeisA297574H1

open Matrix
open scoped Matrix Nat

private def companion {R : Type*} [Ring R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -b, a]

private theorem companion_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b : R) :
    f.mapMatrix (companion a b) = companion (f a) (f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companion, RingHom.mapMatrix_apply]

private theorem det_companion {R : Type*} [CommRing R] (a b : R) :
    (companion a b).det = b := by
  simp [companion, Matrix.det_fin_two_of]

private theorem companion_sq_zero_det {R : Type*} [CommRing R] (a : R) :
    companion a 0 ^ 2 = a • companion a 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companion, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private theorem companion_pow_succ_zero_det {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    companion a 0 ^ (k + 1) = a ^ k • companion a 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k + 1), ih, smul_mul_assoc, ← pow_two, companion_sq_zero_det,
      smul_smul, pow_succ]

/-- Over a field, an eventual period of the companion matrix is already a period
at exponent two. -/
private theorem companion_field_period {F : Type*} [Field F] {a b : F} {r T : ℕ}
    (h : companion a b ^ r * companion a b ^ T = companion a b ^ r) :
    companion a b ^ 2 * companion a b ^ T = companion a b ^ 2 := by
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · simp [companion_sq_zero_det, ha]
    · cases r with
      | zero =>
        have hT : companion a 0 ^ T = 1 := by simpa using h
        rw [hT, mul_one]
      | succ r =>
        rw [companion_pow_succ_zero_det, smul_mul_assoc] at h
        have hC : companion a 0 * companion a 0 ^ T = companion a 0 :=
          (smul_right_injective _ (pow_ne_zero r ha)) h
        rw [pow_two, mul_assoc, hC]
  · have hunit : IsUnit (companion a b) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by simpa [det_companion] using (isUnit_iff_ne_zero.mpr hb))
    have hT : companion a b ^ T = 1 :=
      (hunit.pow r).mul_left_cancel (h.trans (mul_one _).symm)
    rw [hT, mul_one]

/-- A finite monoid has arbitrarily late idempotent powers obtained by taking a
multiple of a period beyond the first repetition. -/
private theorem exists_idempotent_period {M : Type*} [Monoid M] [Finite M] (x : M) (n : ℕ) :
    ∃ r T : ℕ, n < T ∧ x ^ r * x ^ T = x ^ r ∧ IsIdempotentElem (x ^ T) := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => x ^ k)
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  let d := j - i
  have hd : 0 < d := by omega
  have hstep : x ^ i * x ^ d = x ^ i := by
    rw [← pow_add, show i + d = j by omega]
    exact heq.symm
  have hrepeat (k : ℕ) : x ^ i * x ^ (d * k) = x ^ i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hstep]
  let T := d * (i + n + 1)
  have hbig : i + n + 1 ≤ T := by
    dsimp [T]
    simpa using Nat.mul_le_mul_right (i + n + 1) hd
  refine ⟨i, T, by omega, hrepeat _, ?_⟩
  have hTi : T - i + i = T := by omega
  have hT : x ^ (T - i) * x ^ i = x ^ T := by rw [← pow_add, hTi]
  show x ^ T * x ^ T = x ^ T
  calc
    x ^ T * x ^ T = (x ^ (T - i) * x ^ i) * x ^ T := congrArg (· * x ^ T) hT.symm
    _ = x ^ T := by rw [mul_assoc, hrepeat (i + n + 1), hT]

/-- If every entry of an integer matrix is a multiple of (p), every entry
of its (k)-th power is a multiple of (p^k). -/
private theorem pow_dvd_entries (D : Matrix (Fin 2) (Fin 2) ℤ) (p k : ℕ)
    (h : ∀ i j, (p : ℤ) ∣ D i j) (i j : Fin 2) :
    (p : ℤ) ^ k ∣ (D ^ k) i j := by
  classical
  choose q hq using h
  let Q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of q
  have hD : D = (p : ℤ) • Q := by
    ext x y
    exact hq x y
  rw [hD, smul_pow (p : ℤ) Q k]
  exact ⟨(Q ^ k) i j, rfl⟩

private theorem four_mul_factorization_le {n p : ℕ} (hn : 16 ≤ n) (hp : p.Prime) :
    4 * n.factorization p ≤ n := by
  let e := n.factorization p
  change 4 * e ≤ n
  by_cases he : e < 4
  · omega
  have hpow (d : ℕ) : 4 * (4 + d) ≤ 2 ^ (4 + d) := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [show 4 + d.succ = (4 + d) + 1 by omega, pow_succ]
      omega
  calc
    4 * e ≤ 2 ^ e := by simpa [show 4 + (e - 4) = e by omega] using hpow (e - 4)
    _ ≤ p ^ e := Nat.pow_le_pow_left hp.two_le _
    _ ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)

private def reduceMatrix (q : ℕ) :
    Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod q) :=
  (Int.castRingHom (ZMod q)).mapMatrix

@[simp] private theorem reduceMatrix_companion (q : ℕ) (A B : ℤ) :
    reduceMatrix q (companion A B) = companion (A : ZMod q) (B : ZMod q) := by
  unfold reduceMatrix
  rw [companion_map]
  rfl

/-- The companion-matrix powers modulo (n^2) repeat from exponent (n). -/
private theorem companion_period (A B : ℤ) (n : ℕ) (hn : 16 ≤ n) :
    ∃ T : ℕ, n < T ∧ ∀ m : ℕ, m ≡ n [MOD T] →
      companion (A : ZMod (n ^ 2)) (B : ZMod (n ^ 2)) ^ m =
      companion (A : ZMod (n ^ 2)) (B : ZMod (n ^ 2)) ^ n := by
  have hn0 : n ≠ 0 := by omega
  let : NeZero (n ^ 2) := ⟨pow_ne_zero _ hn0⟩
  let C := companion (A : ZMod (n ^ 2)) (B : ZMod (n ^ 2))
  obtain ⟨r, T, hT, hperiod, hE⟩ := exists_idempotent_period C n
  let D := companion A B ^ 2 * (1 - companion A B ^ T)
  have hred (p : ℕ) (hp : p.Prime) (hdiv : p ∣ n ^ 2) : reduceMatrix p D = 0 := by
    let : Fact p.Prime := ⟨hp⟩
    let f := ZMod.castHom hdiv (ZMod p)
    have hC : f.mapMatrix C = companion (A : ZMod p) (B : ZMod p) := by
      dsimp only [C]
      rw [companion_map]
      simp
    have hₚ := congrArg f.mapMatrix hperiod
    simp only [map_mul, map_pow, hC] at hₚ
    simp only [D, map_mul, map_pow, map_sub, map_one, reduceMatrix_companion]
    rw [mul_sub, mul_one, companion_field_period hₚ, sub_self]
  -- Every prime power dividing n² has exponent at most n / 2.
  let k := n / 2
  have hzero : reduceMatrix (n ^ 2) (D ^ k) = 0 := by
    ext i j
    change (((D ^ k) i j : ℤ) : ZMod (n ^ 2)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p l hp hl
    cases l with
    | zero => simp
    | succ l =>
      have hpdiv : p ∣ n ^ 2 := (dvd_pow_self _ (Nat.succ_ne_zero l)).trans hl
      have hentry (x y : Fin 2) : (p : ℤ) ∣ D x y := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        exact congrFun (congrFun (hred p hp hpdiv) x) y
      have hle : l.succ ≤ 2 * n.factorization p := by
        simpa [Nat.factorization_pow] using
          (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hn0)).1 hl
      have hle' : l.succ ≤ k := by
        have := four_mul_factorization_le hn hp
        dsimp [k]
        omega
      have hpk : p ^ k ∣ ((D ^ k) i j).natAbs := by
        apply Int.natCast_dvd.mp
        push_cast
        exact pow_dvd_entries D p k hentry i j
      exact (pow_dvd_pow p hle').trans hpk
  -- The complementary idempotent is unchanged when raised to a positive power.
  have hc : Commute (C ^ 2) (1 - C ^ T) :=
    (Commute.one_right _).sub_right (Commute.pow_pow (Commute.refl C) 2 T)
  have hD : reduceMatrix (n ^ 2) D = C ^ 2 * (1 - C ^ T) := by simp [D, C]
  rw [map_pow, hD, hc.mul_pow, ← pow_mul,
    hE.one_sub.pow_eq (by dsimp [k]; omega)] at hzero
  have hstate : C ^ n * C ^ T = C ^ n := by
    have hexp : n - 2 * k + 2 * k = n := by dsimp [k]; omega
    have hz : C ^ n * (1 - C ^ T) = 0 := by
      calc
        C ^ n * (1 - C ^ T) = C ^ (n - 2 * k) * (C ^ (2 * k) * (1 - C ^ T)) := by
          rw [← mul_assoc, ← pow_add, hexp]
        _ = 0 := by rw [hzero, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at hz
    exact hz.symm
  have hrepeat (j : ℕ) : C ^ (n + T * j) = C ^ n := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, ih, hstate]
  refine ⟨T, hT, fun m hm => ?_⟩
  have hmod : m % T = n := calc
    m % T = n % T := hm
    _ = n := Nat.mod_eq_of_lt hT
  have hindex : m = n + T * (m / T) := by
    simpa [hmod, Nat.add_comm] using (Nat.div_add_mod m T).symm
  change C ^ m = C ^ n
  rw [hindex, hrepeat]

private theorem recurrence_state {R : Type*} [CommRing R] (a b : R) (w : ℕ → R)
    (hw : ∀ k : ℕ, w (k + 2) = a * w (k + 1) - b * w k) (k : ℕ) :
    (companion a b ^ k) *ᵥ ![w 0, w 1] = ![w k, w (k + 1)] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    change companion a b *ᵥ ![w k, w (k + 1)] = ![w (k + 1), w (k + 2)]
    ext i
    fin_cases i
    · simp [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simpa [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, add_comm]
        using (hw k).symm

end OMA.OeisA297574H1

open OMA.S_oeis_a297574 (u v)
open scoped Matrix Nat

theorem OMA.solution : OMA.R_oeis_a297574_R1.H1 := by
  intro A B n hn
  obtain ⟨T, hT, hperiod⟩ := OMA.OeisA297574H1.companion_period A B n hn
  refine ⟨T, by omega, fun m hm => ?_⟩
  have hseq (w : ℕ → ℤ)
      (hw : ∀ k : ℕ, w (k + 2) = A * w (k + 1) - B * w k) :
      w m ≡ w n [ZMOD ((n : ℤ) ^ 2)] := by
    let z (k : ℕ) : ZMod (n ^ 2) := w k
    have hz (k : ℕ) : z (k + 2) = (A : ZMod (n ^ 2)) * z (k + 1) - (B : ZMod (n ^ 2)) * z k := by
      simp [z, hw]
    have hs := OMA.OeisA297574H1.recurrence_state _ _ z hz
    have hvectors := (hs m).symm.trans ((congrArg (fun M => M *ᵥ ![z 0, z 1])
      (hperiod m hm)).trans (hs n))
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
    exact congrFun hvectors (0 : Fin 2)
  exact ⟨hseq (u A B) (fun _ => rfl), hseq (v A B) (fun _ => rfl)⟩
