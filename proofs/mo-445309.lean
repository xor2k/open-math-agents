import OMAStatements.S_mo_445309

namespace OMA.Mo445309
open PowerSeries

private abbrev R := Polynomial ℂ
private abbrev S := PowerSeries R
private noncomputable abbrev D := PowerSeries.derivative R
private noncomputable def M : S := C Polynomial.X
private noncomputable def μ : R := 4 * Polynomial.X * (1 - Polynomial.X)

private noncomputable def δ (f : S) : S :=
  PowerSeries.mk fun n => μ * Polynomial.derivative (coeff n f)

private lemma coeff_δ (f : S) (n : ℕ) :
    coeff n (δ f) = μ * Polynomial.derivative (coeff n f) := coeff_mk _ _

private lemma δ_add (f g : S) : δ (f + g) = δ f + δ g := by
  ext n; simp [coeff_δ, mul_add]

private lemma δ_sub (f g : S) : δ (f - g) = δ f - δ g := by
  ext n; simp [coeff_δ, mul_sub]

private lemma δ_mul (f g : S) : δ (f * g) = δ f * g + f * δ g := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_δ, map_add, coeff_mul, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Polynomial.derivative_mul]
  ring

private lemma δ_sq (f : S) : δ (f ^ 2) = 2 * f * δ f := by
  rw [pow_two, δ_mul]; ring

private lemma δ_C (p : R) : δ (C p) = C (μ * Polynomial.derivative p) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_δ, coeff_C]
  split_ifs <;> simp

private lemma δ_M : δ M = 4 * M * (1 - M) := by
  rw [M, δ_C, μ, Polynomial.derivative_X, mul_one, ← map_one C,
    ← map_ofNat C 4, ← map_mul, ← map_sub, ← map_mul]

private lemma δ_one : δ (1 : S) = 0 := by
  rw [← map_one C, δ_C]; simp

private lemma δ_D (f : S) : δ (D f) = D (δ f) := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_δ, coeff_derivative, Polynomial.derivative_mul]
  ring

private lemma D_M : D M = 0 := by simp [M]

private lemma D_nat (n : ℕ) : D (n : S) = 0 := by
  rw [← map_natCast C n]; exact derivative_C

private lemma D_num (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : S) = 0 := by
  rw [← map_ofNat C n]; exact derivative_C
 
private lemma D_two : D (2 : S) = 0 := D_num 2

private lemma δ_two : δ (2 : S) = 0 := by
  rw [← map_ofNat C 2, δ_C]; simp

private noncomputable def fac (n : ℕ) : R := Polynomial.C (n.factorial : ℂ)

private lemma fac_ne (n : ℕ) : fac n ≠ 0 := by
  simp [fac, Nat.factorial_ne_zero]

private lemma fac_succ (n : ℕ) : fac (n + 1) = ((n + 1 : ℕ) : R) * fac n := by
  rw [fac, Nat.factorial_succ, Nat.cast_mul, Polynomial.C_mul, map_natCast, fac]

private noncomputable def jet (n : ℕ) (f : S) : R := fac n * coeff n f

private lemma jet_ext {f g : S} (h : ∀ n, jet n f = jet n g) : f = g := by
  refine PowerSeries.ext fun n => ?_
  exact mul_left_cancel₀ (fac_ne n) (h n)

private lemma jet_add (n : ℕ) (f g : S) : jet n (f + g) = jet n f + jet n g := by
  simp [jet, mul_add]

private lemma jet_neg (n : ℕ) (f : S) : jet n (-f) = -jet n f := by simp [jet]

private lemma jet_C_mul (n : ℕ) (p : R) (f : S) : jet n (C p * f) = p * jet n f := by
  simp [jet, coeff_C_mul, mul_left_comm]

private lemma jet_D (n : ℕ) (f : S) : jet n (D f) = jet (n + 1) f := by
  rw [jet, coeff_derivative, jet, fac_succ, Nat.cast_succ]; ring

private lemma jet_δ (n : ℕ) (f : S) : jet n (δ f) = μ * Polynomial.derivative (jet n f) := by
  simp [jet, coeff_δ, fac, Polynomial.derivative_mul, mul_left_comm]

private lemma jet_X_zero (f : S) : jet 0 (X * f) = 0 := by
  rw [jet, mul_comm X, coeff_zero_mul_X, mul_zero]

private lemma jet_X_succ (n : ℕ) (f : S) :
    jet (n + 1) (X * f) = ((n + 1 : ℕ) : R) * jet n f := by
  rw [jet, mul_comm X, coeff_succ_mul_X, fac_succ, jet, mul_assoc]

private lemma jet_X_sq (n : ℕ) (f : S) :
    jet (n + 2) (X ^ 2 * f) = ((n + 2 : ℕ) : R) * (((n + 1 : ℕ) : R) * jet n f) := by
  rw [pow_two, mul_assoc, jet_X_succ, jet_X_succ]

private lemma jet_X_sq_zero (f : S) : jet 0 (X ^ 2 * f) = 0 := by
  rw [pow_two, mul_assoc, jet_X_zero]

private lemma jet_X_sq_one (f : S) : jet 1 (X ^ 2 * f) = 0 := by
  rw [pow_two, mul_assoc, show (1 : ℕ) = 0 + 1 by rfl, jet_X_succ, jet_X_zero, mul_zero]

private noncomputable def liftJet (f : ℕ → R) : S :=
  PowerSeries.mk fun n => Polynomial.C ((n.factorial : ℂ)⁻¹) * f n

private lemma jet_lift (f : ℕ → R) (n : ℕ) : jet n (liftJet f) = f n := by
  rw [jet, liftJet, coeff_mk, ← mul_assoc, fac, ← Polynomial.C_mul, mul_inv_cancel₀, map_one, one_mul]
  simp [Nat.factorial_ne_zero]

open OMA.S_mo_445309 (a b)

private noncomputable def p (n : ℕ) : R :=
  Polynomial.C (-(-1 : ℂ) ^ n) * (a n).map (Int.castRingHom ℂ)

private noncomputable def q (n : ℕ) : R :=
  Polynomial.C ((-1 : ℂ) ^ n) * (b n).map (Int.castRingHom ℂ)

private lemma p_rec (n : ℕ) :
    p (n + 2) = -(μ * Polynomial.derivative (p (n + 1)) +
      2 * Polynomial.X * (2 * (n : R) + 2) * p (n + 1) +
      Polynomial.X * ((2 * (n : R) + 2) * (2 * (n : R) + 1) * p n)) := by
  have ha : a (n + 2) =
      4 * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (a (n + 1)) +
      (↑(4 * (n + 1) : ℕ) : Polynomial ℤ) * Polynomial.X * a (n + 1) -
      (↑((2 * n + 2) * (2 * n + 1) : ℕ) : Polynomial ℤ) * Polynomial.X * a n := rfl
  have h := congrArg (Polynomial.map (Int.castRingHom ℂ)) ha
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_natCast, ← Polynomial.derivative_map] at h
  simp only [p, h, μ, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    pow_succ, map_mul, map_neg, map_one, Polynomial.derivative_one]
  push_cast
  ring

private lemma q_rec (n : ℕ) :
    q (n + 2) = -(μ * Polynomial.derivative (q (n + 1)) +
      2 * Polynomial.X * (2 * (n : R) + 3) * q (n + 1) +
      Polynomial.X * ((2 * (n : R) + 3) * (2 * (n : R) + 2) * q n) +
      (1 - Polynomial.X) * q (n + 1)) := by
  have hb : b (n + 2) =
      4 * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (b (n + 1)) +
      (1 + (↑(4 * n + 5 : ℕ) : Polynomial ℤ) * Polynomial.X) * b (n + 1) -
      (↑((2 * n + 3) * (2 * n + 2) : ℕ) : Polynomial ℤ) * Polynomial.X * b n := rfl
  have h := congrArg (Polynomial.map (Int.castRingHom ℂ)) hb
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_natCast, ← Polynomial.derivative_map] at h
  simp only [q, h, μ, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    pow_succ, map_mul, map_neg, map_one, Polynomial.derivative_one]
  push_cast
  ring

private noncomputable def A : S := liftJet fun n => if n % 2 = 0 then p (n / 2) else 0
private noncomputable def B : S := liftJet fun n => if n % 2 = 1 then q (n / 2) else 0

private lemma jet_A (n : ℕ) : jet n A = if n % 2 = 0 then p (n / 2) else 0 := jet_lift _ _
private lemma jet_B (n : ℕ) : jet n B = if n % 2 = 1 then q (n / 2) else 0 := jet_lift _ _

private lemma eq_A :
    δ A = -(D (D A) + 2 * M * X * D A + M * X ^ 2 * A) := by
  suffices h : δ A = -(D (D A) + C (2 * Polynomial.X) * (X * D A) + M * (X ^ 2 * A)) by
    simpa only [M, map_mul, map_ofNat, mul_assoc] using h
  apply jet_ext
  intro d
  simp only [jet_δ, jet_neg, jet_add, jet_D, M, jet_C_mul]
  rcases d with _ | _ | d
  · simp [jet_X_zero, jet_X_sq_zero, jet_A, p, a]
  · simp [jet_X_succ 0, jet_D, jet_X_sq_one, jet_A]
  · simp only [jet_X_succ, jet_X_sq, jet_D, jet_A]
    rcases Nat.even_or_odd' d with ⟨n, rfl | rfl⟩
    · simp only [if_pos (show (2 * n) % 2 = 0 by omega),
        if_pos (show (2 * n + 2) % 2 = 0 by omega),
        if_pos (show (2 * n + 2 + 1 + 1) % 2 = 0 by omega),
        show 2 * n / 2 = n by omega,
        show (2 * n + 2) / 2 = n + 1 by omega,
        show (2 * n + 2 + 1 + 1) / 2 = n + 2 by omega, p_rec]
      push_cast
      ring
    · simp [show (2 * n + 1 + 2) % 2 ≠ 0 by omega,
        show (2 * n + 1 + 2 + 1 + 1) % 2 ≠ 0 by omega]

private lemma eq_B :
    δ B = -(D (D B) + 2 * M * X * D B + M * X ^ 2 * B + (1 - M) * B) := by
  suffices h : δ B = -(D (D B) + C (2 * Polynomial.X) * (X * D B) +
      M * (X ^ 2 * B) + C (1 - Polynomial.X) * B) by
    simpa only [M, map_mul, map_ofNat, map_sub, map_one, mul_assoc] using h
  apply jet_ext
  intro d
  simp only [jet_δ, jet_neg, jet_add, jet_D, M, jet_C_mul]
  rcases d with _ | _ | d
  · simp [jet_X_zero, jet_X_sq_zero, jet_B]
  · simp [jet_X_succ 0, jet_D, jet_X_sq_one, jet_B, q, b]
    ring
  · simp only [jet_X_succ, jet_X_sq, jet_D, jet_B]
    rcases Nat.even_or_odd' d with ⟨n, rfl | rfl⟩
    · simp [show (2 * n + 2) % 2 ≠ 1 by omega,
        show (2 * n + 2 + 1 + 1) % 2 ≠ 1 by omega]
    · simp only [if_pos (show (2 * n + 1) % 2 = 1 by omega),
        if_pos (show (2 * n + 1 + 2) % 2 = 1 by omega),
        if_pos (show (2 * n + 1 + 2 + 1 + 1) % 2 = 1 by omega),
        show (2 * n + 1) / 2 = n by omega,
        show (2 * n + 1 + 2) / 2 = n + 1 by omega,
        show (2 * n + 1 + 2 + 1 + 1) / 2 = n + 2 by omega, q_rec]
      push_cast
      ring

private noncomputable def I (A B : S) : S := A * D (D A) - D A ^ 2 + M * B ^ 2

private noncomputable def J (A B : S) : S :=
  A * D (D B) - 2 * D A * D B + D (D A) * B + (1 + M) * A * B

private noncomputable def K (A B : S) : S :=
  (D B * A - B * D A) ^ 2 - (A ^ 2 - B ^ 2) * (A ^ 2 - M * B ^ 2)

private lemma evolve_I (A B : S)
    (hA : δ A = -(D (D A) + 2 * M * X * D A + M * X ^ 2 * A))
    (hB : δ B = -(D (D B) + 2 * M * X * D B + M * X ^ 2 * B + (1 - M) * B)) :
    A ^ 2 * (δ (I A B) + D (D (I A B))) = 2 * M * K A B
      + I A B * ((-2 * M * X ^ 2 - 4 * M) * A ^ 2 - 2 * D A ^ 2 + 4 * M * B ^ 2 - 2 * I A B)
      + D (I A B) * (2 * A * D A - 2 * M * X * A ^ 2) := by
  simp only [I, K, δ_add, δ_sub, δ_mul, δ_sq, δ_D, δ_M, hA, hB,
    Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, smul_eq_mul,
    nsmul_eq_mul, D_M, derivative_X, D_two, D_nat, map_zero, Derivation.map_one_eq_zero]
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  ring

private lemma evolve_J (A B : S)
    (hA : δ A = -(D (D A) + 2 * M * X * D A + M * X ^ 2 * A))
    (hB : δ B = -(D (D B) + 2 * M * X * D B + M * X ^ 2 * B + (1 - M) * B)) :
    A ^ 3 * (δ (J A B) + D (D (J A B))) = -4 * M * B * K A B
      + J A B * (A ^ 3 * (-(2 * X ^ 2 + 3) * M - 1) - 2 * D A ^ 2 * A + 4 * M * B ^ 2 * A
          - 4 * I A B * A)
      + D (J A B) * (2 * D A * A ^ 2 - 2 * X * M * A ^ 3)
      + I A B * ((4 * M + 4) * B * A ^ 2 - 4 * D B * D A * A + 4 * B * D A ^ 2
          - 8 * M * B ^ 3 + 4 * I A B * B)
      + D (I A B) * (2 * D B * A ^ 2 - 2 * B * D A * A) := by
  simp only [I, J, K, δ_add, δ_sub, δ_mul, δ_D, δ_M, δ_one, δ_two,
    hA, hB, Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, smul_eq_mul,
    nsmul_eq_mul, D_M, derivative_X, D_two, D_nat, map_zero, Derivation.map_one_eq_zero]
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  ring

private lemma evolve_K (A B : S) :
    A * D (K A B) - 4 * D A * K A B =
      2 * (D B * A - B * D A) * (A * J A B - 2 * B * I A B) := by
  simp only [I, J, K, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
    smul_eq_mul, nsmul_eq_mul, D_M, mul_zero, add_zero]
  ring

private lemma coeff_A0 : coeff 0 A = 1 := by
  simpa [jet, fac, p, a] using jet_A 0

private lemma coeff_A1 : coeff 1 A = 0 := by
  simpa [jet, fac] using jet_A 1

private lemma coeff_A2 : coeff 2 A = 0 := by
  have h : (2 : R) * coeff 2 A = 0 := by
    simpa [jet, fac, Nat.factorial_succ, p, a] using jet_A 2
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private lemma coeff_A3 : coeff 3 A = 0 := by
  have h : (6 : R) * coeff 3 A = 0 := by
    simpa [jet, fac, Nat.factorial_succ] using jet_A 3
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private lemma coeff_B0 : coeff 0 B = 0 := by
  simpa [jet, fac] using jet_B 0

private lemma coeff_B1 : coeff 1 B = 1 := by
  simpa [jet, fac, q, b] using jet_B 1

private lemma coeff_B2 : coeff 2 B = 0 := by
  have h : (2 : R) * coeff 2 B = 0 := by
    simpa [jet, fac, Nat.factorial_succ] using jet_B 2
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private lemma coeff_B3 : (6 : R) * coeff 3 B = -(1 + Polynomial.X) := by
  rw [← map_ofNat Polynomial.C 6]
  simpa [jet, fac, Nat.factorial_succ, q, b] using jet_B 3

private lemma coeff_mul_one {T : Type*} [Semiring T] (f g : PowerSeries T) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private lemma coeff_mul_zero {T : Type*} [Semiring T] (f g : PowerSeries T) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp only [coeff_zero_eq_constantCoeff_apply, map_mul]

private lemma coeff_I0 : coeff 0 (I A B) = 0 := by
  simp only [I, map_add, map_sub, pow_two, coeff_mul_zero, coeff_derivative, coeff_A0, coeff_B0]
  norm_num [coeff_A1, coeff_A2]

private lemma coeff_I1 : coeff 1 (I A B) = 0 := by
  simp only [I, map_add, map_sub, pow_two, coeff_mul_one, coeff_mul_zero, coeff_derivative,
    coeff_A0, coeff_A1, coeff_B0, coeff_B1, M, coeff_C]
  norm_num [coeff_A1, coeff_A2, coeff_A3]

private lemma coeff_J0 : coeff 0 (J A B) = 0 := by
  simp only [J, map_add, map_sub, coeff_mul_zero, coeff_derivative, coeff_A0, coeff_B0]
  norm_num [coeff_A1, coeff_B2]

private lemma coeff_J1 : coeff 1 (J A B) = 0 := by
  simp only [J, map_add, map_sub, coeff_mul_one, coeff_mul_zero, coeff_derivative,
    coeff_A0, coeff_A1, coeff_B0, coeff_B1, M, coeff_C, coeff_one]
  push_cast
  norm_num [coeff_A1, coeff_A2, coeff_B2]
  linear_combination coeff_B3

private lemma coeff_K0 : coeff 0 (K A B) = 0 := by
  simp only [K, map_sub, pow_two, coeff_mul_zero, coeff_derivative, coeff_A0, coeff_B0]
  norm_num [coeff_B1]

private def V (f : S) (n : ℕ) : Prop := ∀ j < n, coeff j f = 0

private lemma v_add {f g : S} {n : ℕ} (hf : V f n) (hg : V g n) : V (f + g) n := by
  intro j hj
  simp [hf j hj, hg j hj]

private lemma v_sub {f g : S} {n : ℕ} (hf : V f n) (hg : V g n) : V (f - g) n := by
  intro j hj
  simp [hf j hj, hg j hj]

private lemma v_mul_right {g : S} {n : ℕ} (hg : V g n) (f : S) : V (f * g) n := by
  intro j hj
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hg p.2 (by omega), mul_zero]

private lemma v_mul_left {f : S} {n : ℕ} (hf : V f n) (g : S) : V (f * g) n := by
  rw [mul_comm]
  exact v_mul_right hf g

private lemma v_D {f : S} {n : ℕ} (hf : V f (n + 1)) : V (D f) n := by
  intro j hj
  rw [coeff_derivative, hf (j + 1) (by omega), zero_mul]

private lemma v_δ {f : S} {n : ℕ} (hf : V f n) : V (δ f) n := by
  intro j hj
  rw [coeff_δ, hf j hj, Polynomial.derivative_zero, mul_zero]

private lemma v_drop {f : S} {n : ℕ} (hf : V f (n + 1)) : V f n :=
  fun j hj => hf j (by omega)

private lemma v_extend {f : S} {n : ℕ} (hf : V f n) (hn : coeff n f = 0) : V f (n + 1) := by
  intro j hj
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj'
  · exact hn
  · exact hf j hj'

private lemma leading {f g : S} {n : ℕ} (hf : coeff 0 f = 1) (hg : V g n) :
    coeff n (f * g) = coeff n g := by
  rw [coeff_mul, Finset.sum_eq_single (0, n)]
  · rw [hf, one_mul]
  · intro p hp hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hlt : p.2 < n := by
      by_contra! h
      apply hne
      exact Prod.ext (by omega) (by omega)
    rw [hg p.2 hlt, mul_zero]
  · simp

private lemma step₂ {U F T : S} {n : ℕ} (hU : coeff 0 U = 1)
    (hF : V F (n + 2)) (hT : V T (n + 1))
    (h : U * (δ F + D (D F)) = T) : V F (n + 3) := by
  have hh : coeff n (U * (δ F + D (D F))) = coeff n T := congrArg (coeff n) h
  rw [leading hU (v_add (v_δ (v_drop (v_drop hF))) (v_D (v_D hF))),
    map_add, v_δ hF n (by omega), zero_add, hT n (by omega),
    coeff_derivative, coeff_derivative] at hh
  simp only [← Nat.cast_succ] at hh
  exact v_extend hF ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))))

private lemma step₁ {U F T : S} {n : ℕ} (hU : coeff 0 U = 1)
    (hF : V F (n + 1)) (hT : V T (n + 1))
    (h : U * D F = T) : V F (n + 2) := by
  have hh : coeff n (U * D F) = coeff n T := congrArg (coeff n) h
  rw [leading hU (v_D hF), hT n (by omega), coeff_derivative] at hh
  simp only [← Nat.cast_succ] at hh
  exact v_extend hF ((mul_eq_zero.mp hh).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))

private lemma vanish (n : ℕ) : V (I A B) (n + 2) ∧ V (J A B) (n + 2) ∧ V (K A B) (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      interval_cases j
      · exact coeff_I0
      · exact coeff_I1
    · intro j hj
      interval_cases j
      · exact coeff_J0
      · exact coeff_J1
    · intro j hj
      interval_cases j
      exact coeff_K0
  | succ n ih =>
    obtain ⟨hI, hJ, hK⟩ := ih
    have hI' := v_drop hI
    have hJ' := v_drop hJ
    have hDI := v_D hI
    have hDJ := v_D hJ
    have hA2 : coeff 0 (A ^ 2) = 1 := by rw [pow_two, coeff_mul_zero, coeff_A0, one_mul]
    have hA3 : coeff 0 (A ^ 3) = 1 := by rw [pow_succ, coeff_mul_zero, hA2, coeff_A0, one_mul]
    refine ⟨step₂ hA2 hI ?_ (evolve_I A B eq_A eq_B),
      step₂ hA3 hJ ?_ (evolve_J A B eq_A eq_B),
      step₁ coeff_A0 hK ?_ (sub_eq_iff_eq_add.mp (evolve_K A B))⟩
    · exact v_add (v_add (v_mul_right hK _) (v_mul_left hI' _)) (v_mul_left hDI _)
    · exact v_add (v_add (v_add (v_add (v_mul_right hK _) (v_mul_left hJ' _))
        (v_mul_left hDJ _)) (v_mul_left hI' _)) (v_mul_left hDI _)
    · exact v_add (v_mul_right (v_sub (v_mul_right hJ' _) (v_mul_right hI' _)) _)
        (v_mul_right hK _)

private lemma I_zero : I A B = 0 :=
  PowerSeries.ext fun n => by rw [map_zero]; exact (vanish n).1 n (by omega)

private lemma J_zero : J A B = 0 :=
  PowerSeries.ext fun n => by rw [map_zero]; exact (vanish n).2.1 n (by omega)

private noncomputable def specialize (k : ℂ) : S →+* PowerSeries ℂ :=
  PowerSeries.map (Polynomial.evalRingHom (k ^ 2))

private lemma specialize_D (k : ℂ) (f : S) :
    specialize k (D f) = PowerSeries.derivative ℂ (specialize k f) := by
  refine PowerSeries.ext fun n => ?_
  simp [specialize, coeff_map, coeff_derivative]

private lemma specialize_A (k : ℂ) :
    specialize k A = OMA.S_mo_445309.denominator k := by
  refine PowerSeries.ext fun n => ?_
  simp only [specialize, coeff_map, A, liftJet, coeff_mk, OMA.S_mo_445309.denominator]
  split_ifs
  · simp only [p, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, div_eq_mul_inv]
    ring
  · simp

private lemma specialize_B (k : ℂ) :
    specialize k B = OMA.S_mo_445309.numerator k := by
  refine PowerSeries.ext fun n => ?_
  simp only [specialize, coeff_map, B, liftJet, coeff_mk, OMA.S_mo_445309.numerator]
  split_ifs
  · simp only [q, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, div_eq_mul_inv]
    ring
  · simp

private lemma specialize_M (k : ℂ) : specialize k M = C (k ^ 2) := by
  refine PowerSeries.ext fun n => ?_
  simp only [specialize, coeff_map, M, coeff_C]
  split_ifs <;> simp

private lemma assemble (k : ℂ) (U W : PowerSeries ℂ)
    (hU0 : coeff 0 U = 1) (hU1 : coeff 1 U = 0)
    (hW0 : coeff 0 W = 0) (hW1 : coeff 1 W = 1)
    (hI : U * derivative ℂ (derivative ℂ U) - derivative ℂ U ^ 2 + C (k ^ 2) * W ^ 2 = 0)
    (hJ : U * derivative ℂ (derivative ℂ W) - 2 * derivative ℂ U * derivative ℂ W +
      derivative ℂ (derivative ℂ U) * W + (1 + C (k ^ 2)) * U * W = 0) :
    OMA.S_mo_445309.IsWeierstrassExpansion k U W := by
  let d := derivative ℂ
  let m := C (k ^ 2)
  change U * d (d U) - d U ^ 2 + m * W ^ 2 = 0 at hI
  change U * d (d W) - 2 * d U * d W + d (d U) * W + (1 + m) * U * W = 0 at hJ
  have hunit : IsUnit U := isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply, hU0]; exact isUnit_one)
  let u := hunit.unit
  have hu : (u : PowerSeries ℂ) = U := hunit.unit_spec
  let sn : PowerSeries ℂ := W * ↑u⁻¹
  have hW : W = U * sn := by
    rw [← hu]
    simp [sn, mul_left_comm]
  have hs0 : coeff 0 sn = 0 := by
    have h := congrArg (coeff 0) hW
    simpa only [coeff_mul_zero, hW0, hU0, one_mul] using h.symm
  have hs1 : coeff 1 sn = 1 := by
    have h := congrArg (coeff 1) hW
    simpa only [coeff_mul_one, hW1, hU0, hU1, one_mul, zero_mul, add_zero] using h.symm
  refine ⟨sn, hs0, hs1, ?_, hU0, hU1, hW, ?_⟩
  · change d (d sn) = -(1 + m) * sn + 2 * m * sn ^ 3
    have hkey : U ^ 2 * (d (d sn) - (-(1 + m) * sn + 2 * m * sn ^ 3)) = 0 := by
      calc
        _ = (U * d (d (U * sn)) - 2 * d U * d (U * sn) + d (d U) * (U * sn) +
                (1 + m) * U * (U * sn)) -
              2 * sn * (U * d (d U) - d U ^ 2 + m * (U * sn) ^ 2) := by
          simp only [Derivation.leibniz, map_add, smul_eq_mul]
          ring
        _ = 0 := by rw [← hW, hI, hJ]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left (pow_ne_zero _ hunit.ne_zero))
  · change U * d (d U) - d U ^ 2 = -m * W ^ 2
    simpa only [neg_mul] using eq_neg_of_add_eq_zero_left hI

end OMA.Mo445309

open OMA.Mo445309 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_445309.main := by
  intro k
  rw [← specialize_A k, ← specialize_B k]
  apply assemble
  · simp [specialize, coeff_map, coeff_A0]
  · simp [specialize, coeff_map, coeff_A1]
  · simp [specialize, coeff_map, coeff_B0]
  · simp [specialize, coeff_map, coeff_B1]
  · have h : specialize k (I A B) = specialize k 0 := congrArg (specialize k) I_zero
    simpa only [I, map_add, map_sub, map_mul, map_pow, map_zero, specialize_D, specialize_M] using h
  · have h : specialize k (J A B) = specialize k 0 := congrArg (specialize k) J_zero
    simpa only [J, map_add, map_sub, map_mul, map_ofNat, map_one, map_zero,
      specialize_D, specialize_M] using h
