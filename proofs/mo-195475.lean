import OMAStatements.S_mo_195475

/-!
# Linear forms with best approximation vectors lying in a subspace

We construct an explicit vector `mVec = ![m0, m1, √2]` in `ℝ³` where `m0` and `m1`
are rapidly converging dyadic series with interleaved exponents `e (2*k+1)` and `e (2*k+2)`
(`e 0 = 0`, `e (n + 1) = 5 * e n + 6`).
We prove:
1. Any `u : Fin 3 → ℤ` with `u 2 ≠ 0` has `approximationError mVec u ≥ 3 / (16 * Q³)`
   for `Q = 2 ^ e (n + 1)` bracketing `‖u‖_∞`, whereas a shorter axis vector `v` along
   the first or second coordinate achieves `approximationError mVec v ≤ 1 / (32 * Q³)`,
   so no best approximation vector can have nonzero last coordinate.
2. `1, m0, m1, √2` are linearly independent over `ℚ` by combining the nonzero error bound
   when `u 2 ≠ 0` with dyadic denominator-clearing bounds for `m0` and `m1`.
-/

namespace MO195475

open scoped BigOperators

def e : ℕ → ℕ
  | 0 => 0
  | n + 1 => 5 * e n + 6

def q (n : ℕ) : ℕ := 2 ^ e n

@[simp] lemma e_zero : e 0 = 0 := rfl
@[simp] lemma q_zero : q 0 = 1 := rfl

lemma e_strictMono : StrictMono e :=
  strictMono_nat_of_lt_succ fun n => by simp only [e]; omega

lemma e_mono : Monotone e := e_strictMono.monotone

lemma e_ge_self (n : ℕ) : n ≤ e n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [e]; omega

lemma q_pos (n : ℕ) : 0 < q n := Nat.pow_pos (by norm_num)

lemma q_pos_real (n : ℕ) : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast q_pos n

lemma q_ge_one (n : ℕ) : 1 ≤ q n := q_pos n

lemma q_ge_one_real (n : ℕ) : (1 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast q_ge_one n

lemma q_strictMono : StrictMono q := fun _ _ h =>
  Nat.pow_lt_pow_right (by norm_num) (e_strictMono h)

lemma q_mono : Monotone q := q_strictMono.monotone

lemma le_q_self (n : ℕ) : n ≤ q n := by
  have h1 : n ≤ e n := e_ge_self n
  have h2 : e n < 2 ^ e n := Nat.lt_pow_self (by norm_num)
  exact h1.trans h2.le

lemma q_succ (n : ℕ) : q (n + 1) = 64 * (q n) ^ 5 := by
  simp only [q, e]
  rw [pow_add, mul_comm 5 (e n), pow_mul]
  norm_num [mul_comm]

lemma q_succ_real (n : ℕ) : (q (n + 1) : ℝ) = 64 * (q n : ℝ) ^ 5 := by
  exact_mod_cast q_succ n

lemma q_succ_ge_64_pow4 (n : ℕ) : (64 : ℝ) * (q n : ℝ) ^ 4 ≤ (q (n + 1) : ℝ) := by
  rw [q_succ_real]
  have h1 : (1 : ℝ) ≤ (q n : ℝ) := q_ge_one_real n
  have h0 : 0 ≤ (q n : ℝ) := zero_le_one.trans h1
  nlinarith [pow_nonneg h0 4]

lemma q_dvd_of_le {a b : ℕ} (hab : a ≤ b) : q a ∣ q b :=
  Nat.pow_dvd_pow 2 (e_mono hab)

lemma e_add_two_mul (m j : ℕ) : e m + j ≤ e (m + 2 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : e (m + 2 * j) < e (m + 2 * (j + 1)) := e_strictMono (by omega)
    omega

noncomputable def term (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ e n

lemma term_eq_inv_q (n : ℕ) : term n = 1 / (q n : ℝ) := by
  simp only [term, q, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]

lemma term_pos (n : ℕ) : 0 < term n := by
  rw [term_eq_inv_q]
  exact div_pos zero_lt_one (q_pos_real n)

lemma term_shift_le (m j : ℕ) : term (m + 2 * j) ≤ term m * (1 / 2 : ℝ) ^ j := by
  have hpow : e m + j ≤ e (m + 2 * j) := e_add_two_mul m j
  have hle : (1 / 2 : ℝ) ^ e (m + 2 * j) ≤ (1 / 2 : ℝ) ^ (e m + j) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow
  simpa [term, pow_add] using hle

lemma summable_term_shift (m : ℕ) : Summable (fun j : ℕ => term (m + 2 * j)) := by
  refine Summable.of_nonneg_of_le (fun j => (term_pos _).le) (term_shift_le m) ?_
  exact summable_geometric_two.mul_left (term m)

lemma tsum_term_shift_pos (m : ℕ) : 0 < ∑' j : ℕ, term (m + 2 * j) := by
  have h := (summable_term_shift m).le_tsum 0 (fun j _ => (term_pos _).le)
  simp only [mul_zero, add_zero] at h
  exact (term_pos m).trans_le h

lemma tsum_term_shift_le (m : ℕ) : (∑' j : ℕ, term (m + 2 * j)) ≤ 2 / (q m : ℝ) := by
  have hsum : Summable (fun j : ℕ => term m * (1 / 2 : ℝ) ^ j) :=
    summable_geometric_two.mul_left (term m)
  have hle := (summable_term_shift m).tsum_le_tsum (term_shift_le m) hsum
  rw [tsum_mul_left, tsum_geometric_two, term_eq_inv_q m] at hle
  linarith [show (1 / (q m : ℝ)) * 2 = 2 / (q m : ℝ) from by ring]

noncomputable def m0 : ℝ := ∑' k : ℕ, term (2 * k + 1)
noncomputable def m1 : ℝ := ∑' k : ℕ, term (2 * k + 2)
noncomputable def delta (k : ℕ) : ℝ := ∑' j : ℕ, term (2 * (j + k) + 1)
noncomputable def eta (k : ℕ) : ℝ := ∑' j : ℕ, term (2 * (j + k) + 2)
noncomputable def mVec : Fin 3 → ℝ := ![m0, m1, Real.sqrt 2]

lemma summable_m0 : Summable (fun k : ℕ => term (2 * k + 1)) := by
  have h := summable_term_shift 1
  refine h.congr fun j => ?_
  ring_nf

lemma summable_m1 : Summable (fun k : ℕ => term (2 * k + 2)) := by
  have h := summable_term_shift 2
  refine h.congr fun j => ?_
  ring_nf

lemma delta_eq_shift (k : ℕ) : delta k = ∑' j : ℕ, term ((2 * k + 1) + 2 * j) := by
  refine tsum_congr fun j => ?_
  ring_nf

lemma eta_eq_shift (k : ℕ) : eta k = ∑' j : ℕ, term ((2 * k + 2) + 2 * j) := by
  refine tsum_congr fun j => ?_
  ring_nf

lemma delta_pos (k : ℕ) : 0 < delta k := by
  rw [delta_eq_shift]
  exact tsum_term_shift_pos (2 * k + 1)

lemma delta_le (k : ℕ) : delta k ≤ 2 / (q (2 * k + 1) : ℝ) := by
  rw [delta_eq_shift]
  exact tsum_term_shift_le (2 * k + 1)

lemma eta_pos (k : ℕ) : 0 < eta k := by
  rw [eta_eq_shift]
  exact tsum_term_shift_pos (2 * k + 2)

lemma eta_le (k : ℕ) : eta k ≤ 2 / (q (2 * k + 2) : ℝ) := by
  rw [eta_eq_shift]
  exact tsum_term_shift_le (2 * k + 2)

lemma m0_split (k : ℕ) : m0 = (∑ j ∈ Finset.range k, term (2 * j + 1)) + delta k := by
  have h := (summable_m0.sum_add_tsum_nat_add k).symm
  simpa [m0, delta, add_comm, add_left_comm, add_assoc] using h

lemma m1_split (k : ℕ) : m1 = (∑ j ∈ Finset.range k, term (2 * j + 2)) + eta k := by
  have h := (summable_m1.sum_add_tsum_nat_add k).symm
  simpa [m1, eta, add_comm, add_left_comm, add_assoc] using h

lemma delta_eq_term_add (k : ℕ) : delta k = term (2 * k + 1) + delta (k + 1) := by
  have hs : Summable (fun j : ℕ => term (2 * (j + k) + 1)) := by
    rw [show (fun j : ℕ => term (2 * (j + k) + 1)) = (fun j : ℕ => term ((2 * k + 1) + 2 * j)) by
      funext j; ring_nf]
    exact summable_term_shift (2 * k + 1)
  have h := hs.tsum_eq_zero_add
  simpa [delta, add_assoc, add_comm, add_left_comm] using h

lemma eta_eq_term_add (k : ℕ) : eta k = term (2 * k + 2) + eta (k + 1) := by
  have hs : Summable (fun j : ℕ => term (2 * (j + k) + 2)) := by
    rw [show (fun j : ℕ => term (2 * (j + k) + 2)) = (fun j : ℕ => term ((2 * k + 2) + 2 * j)) by
      funext j; ring_nf]
    exact summable_term_shift (2 * k + 2)
  have h := hs.tsum_eq_zero_add
  simpa [eta, add_assoc, add_comm, add_left_comm] using h

lemma q_mul_term_int {a b : ℕ} (hab : a ≤ b) : ∃ z : ℤ, (q b : ℝ) * term a = (z : ℝ) := by
  refine ⟨((2 ^ (e b - e a) : ℕ) : ℤ), ?_⟩
  rw [term_eq_inv_q a, mul_one_div, q, q]
  have hpow : e a ≤ e b := e_mono hab
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  push_cast
  rw [div_eq_iff (pow_ne_zero _ h2ne), ← pow_add, Nat.sub_add_cancel hpow]

lemma q_mul_m0_part_int {k b : ℕ} (hkb : ∀ j < k, 2 * j + 1 ≤ b) :
    ∃ P : ℤ, (q b : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 1)) = (P : ℝ) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih (fun j hj => hkb j (Nat.lt_succ_of_lt hj)) with ⟨P, hP⟩
    rcases q_mul_term_int (hkb k (Nat.lt_succ_self k)) with ⟨z, hz⟩
    refine ⟨P + z, ?_⟩
    rw [Finset.sum_range_succ, mul_add, hP, hz]
    push_cast
    ring

lemma q_mul_m1_part_int {k b : ℕ} (hkb : ∀ j < k, 2 * j + 2 ≤ b) :
    ∃ P : ℤ, (q b : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 2)) = (P : ℝ) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih (fun j hj => hkb j (Nat.lt_succ_of_lt hj)) with ⟨P, hP⟩
    rcases q_mul_term_int (hkb k (Nat.lt_succ_self k)) with ⟨z, hz⟩
    refine ⟨P + z, ?_⟩
    rw [Finset.sum_range_succ, mul_add, hP, hz]
    push_cast
    ring

lemma sqrt_two_approx (A B : ℤ) (hA : A ≠ 0) :
    1 / (4 * |(A : ℝ)|) ≤ |(A : ℝ) * Real.sqrt 2 - (B : ℝ)| := by
  have hA_real : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hA_pos : 0 < |(A : ℝ)| := abs_pos.mpr hA_real
  have hA_ge1 : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
  have hne_sq : 2 * A ^ 2 ≠ B ^ 2 := by
    intro heq
    have heqR : 2 * (A : ℝ) ^ 2 = (B : ℝ) ^ 2 := by exact_mod_cast heq
    have hsq : (Real.sqrt 2) ^ 2 = (|(B : ℝ)| / |(A : ℝ)|) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), div_pow, sq_abs, sq_abs, ← heqR]
      field_simp
    have hsqrt_eq : Real.sqrt 2 = |(B : ℝ)| / |(A : ℝ)| := by
      have h1 : Real.sqrt 2 = |Real.sqrt 2| := (abs_of_pos (Real.sqrt_pos.mpr (by norm_num))).symm
      have h2 : |(B : ℝ)| / |(A : ℝ)| = |(|(B : ℝ)| / |(A : ℝ)|)| :=
        (abs_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))).symm
      rw [h1, h2, ← sq_eq_sq_iff_abs_eq_abs]
      exact hsq
    have hrat : Real.sqrt 2 = ((|(B : ℤ)| / |(A : ℤ)| : ℚ) : ℝ) := by
      rw [hsqrt_eq]
      push_cast
      rfl
    exact irrational_sqrt_two.ne_rat (|(B : ℤ)| / |(A : ℤ)|) hrat
  have hdiff_ne0 : 2 * A ^ 2 - B ^ 2 ≠ 0 := sub_ne_zero.mpr hne_sq
  have hdiff_ge1 : (1 : ℝ) ≤ |2 * (A : ℝ) ^ 2 - (B : ℝ) ^ 2| := by
    exact_mod_cast Int.one_le_abs hdiff_ne0
  by_cases hsmall : |(A : ℝ) * Real.sqrt 2 - (B : ℝ)| < 1
  · have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hB_bound : |(B : ℝ)| < |(A : ℝ)| * Real.sqrt 2 + 1 := by
      have htri : |(B : ℝ)| = |(A : ℝ) * Real.sqrt 2 - ((A : ℝ) * Real.sqrt 2 - (B : ℝ))| := by
        ring_nf
      rw [htri]
      calc |(A : ℝ) * Real.sqrt 2 - ((A : ℝ) * Real.sqrt 2 - (B : ℝ))|
          ≤ |(A : ℝ) * Real.sqrt 2| + |(A : ℝ) * Real.sqrt 2 - (B : ℝ)| := abs_sub _ _
        _ < |(A : ℝ)| * Real.sqrt 2 + 1 := by
          rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          linarith
    have hsum_bound : |(A : ℝ) * Real.sqrt 2 + (B : ℝ)| ≤ 4 * |(A : ℝ)| := by
      calc |(A : ℝ) * Real.sqrt 2 + (B : ℝ)|
          ≤ |(A : ℝ) * Real.sqrt 2| + |(B : ℝ)| := abs_add_le _ _
        _ ≤ |(A : ℝ)| * Real.sqrt 2 + (|(A : ℝ)| * Real.sqrt 2 + 1) := by
          rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          linarith
        _ ≤ |(A : ℝ)| * (3 / 2) + (|(A : ℝ)| * (3 / 2) + |(A : ℝ)|) := by
          nlinarith [hsqrt_lt, hA_pos, hA_ge1]
        _ = 4 * |(A : ℝ)| := by ring
    have hprod_id : |2 * (A : ℝ) ^ 2 - (B : ℝ) ^ 2| =
        |(A : ℝ) * Real.sqrt 2 - (B : ℝ)| * |(A : ℝ) * Real.sqrt 2 + (B : ℝ)| := by
      rw [← abs_mul]
      congr 1
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc 2 * (A : ℝ) ^ 2 - (B : ℝ) ^ 2
          = (A : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 - (B : ℝ) ^ 2 := by rw [hsq2]; ring
        _ = ((A : ℝ) * Real.sqrt 2 - (B : ℝ)) * ((A : ℝ) * Real.sqrt 2 + (B : ℝ)) := by ring
    have hle : (1 : ℝ) ≤ |(A : ℝ) * Real.sqrt 2 - (B : ℝ)| * (4 * |(A : ℝ)|) := by
      calc (1 : ℝ) ≤ |2 * (A : ℝ) ^ 2 - (B : ℝ) ^ 2| := hdiff_ge1
        _ = |(A : ℝ) * Real.sqrt 2 - (B : ℝ)| * |(A : ℝ) * Real.sqrt 2 + (B : ℝ)| := hprod_id
        _ ≤ |(A : ℝ) * Real.sqrt 2 - (B : ℝ)| * (4 * |(A : ℝ)|) :=
          mul_le_mul_of_nonneg_left hsum_bound (abs_nonneg _)
    exact (div_le_iff₀ (by positivity)).mpr hle
  · have hge1 : 1 ≤ |(A : ℝ) * Real.sqrt 2 - (B : ℝ)| := not_lt.mp hsmall
    have hdiv_le1 : 1 / (4 * |(A : ℝ)|) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact hdiv_le1.trans hge1

lemma approxError_le_abs (u : Fin 3 → ℤ) (t : ℤ) :
    OMA.S_mo_195475.approximationError mVec u ≤ |(∑ i, mVec i * (u i : ℝ)) - (t : ℝ)| := by
  simpa [OMA.S_mo_195475.approximationError, Real.dist_eq] using
    Metric.infDist_le_dist_of_mem (Set.mem_range_self t : (t : ℝ) ∈ Set.range (fun k : ℤ => (k : ℝ)))

lemma le_approxError_of_forall (u : Fin 3 → ℤ) {c : ℝ}
    (h : ∀ t : ℤ, c ≤ |(∑ i, mVec i * (u i : ℝ)) - (t : ℝ)|) :
    c ≤ OMA.S_mo_195475.approximationError mVec u := by
  have hne : (Set.range (fun k : ℤ => (k : ℝ))).Nonempty := ⟨(0 : ℝ), (0 : ℤ), by simp⟩
  refine (Metric.le_infDist hne).mpr ?_
  rintro y ⟨t, rfl⟩
  simpa [Real.dist_eq] using h t

lemma sum_mVec_three (u : Fin 3 → ℤ) :
    ∑ i, mVec i * (u i : ℝ) = (u 0 : ℝ) * m0 + (u 1 : ℝ) * m1 + (u 2 : ℝ) * Real.sqrt 2 := by
  rw [Fin.sum_univ_three]
  simp only [mVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma lengthSq_three (u : Fin 3 → ℤ) :
    OMA.S_mo_195475.lengthSq u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [OMA.S_mo_195475.lengthSq, Fin.sum_univ_three]

lemma abs_cast_le_of_natAbs_le {z : ℤ} {M : ℕ} (h : z.natAbs ≤ M) : |(z : ℝ)| ≤ (M : ℝ) := by
  have h1 : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
  rw [← Int.cast_abs, h1]
  exact_mod_cast h

lemma u_lower_of_approx (u : Fin 3 → ℤ) (hu2 : u 2 ≠ 0) (Q_nat : ℕ) (hQ_pos_nat : 0 < Q_nat)
    (P0_full P1_full : ℤ) (err0 err1 : ℝ)
    (hu0Q : |(u 0 : ℝ)| ≤ (Q_nat : ℝ)) (hu1Q : |(u 1 : ℝ)| ≤ (Q_nat : ℝ)) (hu2Q : |(u 2 : ℝ)| ≤ (Q_nat : ℝ))
    (herr0_pos : 0 < err0) (herr1_pos : 0 < err1)
    (herr0_le : err0 ≤ 2 / (64 * (Q_nat : ℝ) ^ 5))
    (herr1_le : err1 ≤ 2 / (64 * (Q_nat : ℝ) ^ 5))
    (hsum_split : (Q_nat : ℝ) * (∑ i, mVec i * (u i : ℝ)) =
      (u 0 : ℝ) * (P0_full : ℝ) + (u 1 : ℝ) * (P1_full : ℝ) +
      (Q_nat : ℝ) * ((u 2 : ℝ) * Real.sqrt 2) +
      (Q_nat : ℝ) * ((u 0 : ℝ) * err0 + (u 1 : ℝ) * err1)) :
    3 / (16 * (Q_nat : ℝ) ^ 3) ≤ OMA.S_mo_195475.approximationError mVec u := by
  set Q : ℝ := (Q_nat : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr hQ_pos_nat
  have hQ_ge1 : 1 ≤ Q := Nat.one_le_cast.mpr hQ_pos_nat
  have hQ2_pos : 0 < Q ^ 2 := pow_pos hQ_pos 2
  have hQ3_pos : 0 < Q ^ 3 := pow_pos hQ_pos 3
  refine le_approxError_of_forall u fun t => ?_
  have happrox := sqrt_two_approx ((Q_nat : ℤ) * u 2)
    ((Q_nat : ℤ) * t - (u 0 * P0_full + u 1 * P1_full))
    (mul_ne_zero (by exact_mod_cast hQ_pos_nat.ne') hu2)
  have hA_bound : |(↑((Q_nat : ℤ) * u 2) : ℝ)| ≤ Q ^ 2 := by
    push_cast
    rw [abs_mul, abs_of_pos hQ_pos, sq]
    exact mul_le_mul_of_nonneg_left hu2Q hQ_pos.le
  have hA_pos : 0 < |(↑((Q_nat : ℤ) * u 2) : ℝ)| := abs_pos.mpr (by
    push_cast
    exact mul_ne_zero hQ_pos.ne' (Int.cast_ne_zero.mpr hu2))
  have hmain : 1 / (4 * Q ^ 2) ≤
      |(↑((Q_nat : ℤ) * u 2) : ℝ) * Real.sqrt 2 -
        (↑((Q_nat : ℤ) * t - (u 0 * P0_full + u 1 * P1_full)) : ℝ)| := by
    have h1 : 1 / (4 * Q ^ 2) ≤ 1 / (4 * |(↑((Q_nat : ℤ) * u 2) : ℝ)|) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) hA_pos) (by linarith)
    exact h1.trans happrox
  have hpert : |Q * ((u 0 : ℝ) * err0 + (u 1 : ℝ) * err1)| ≤ 1 / (16 * Q ^ 2) := by
    have htri : |Q * ((u 0 : ℝ) * err0 + (u 1 : ℝ) * err1)| ≤
        Q * (|(u 0 : ℝ)| * err0 + |(u 1 : ℝ)| * err1) := by
      rw [abs_mul, abs_of_pos hQ_pos]
      refine mul_le_mul_of_nonneg_left ?_ hQ_pos.le
      calc |(u 0 : ℝ) * err0 + (u 1 : ℝ) * err1|
          ≤ |(u 0 : ℝ) * err0| + |(u 1 : ℝ) * err1| := abs_add_le _ _
        _ = |(u 0 : ℝ)| * err0 + |(u 1 : ℝ)| * err1 := by
          rw [abs_mul, abs_mul, abs_of_pos herr0_pos, abs_of_pos herr1_pos]
    have hsum_bd : |(u 0 : ℝ)| * err0 + |(u 1 : ℝ)| * err1 ≤
        Q * (2 / (64 * Q ^ 5)) + Q * (2 / (64 * Q ^ 5)) :=
      add_le_add
        (mul_le_mul hu0Q herr0_le herr0_pos.le hQ_pos.le)
        (mul_le_mul hu1Q herr1_le herr1_pos.le hQ_pos.le)
    have hcalc : Q * (Q * (2 / (64 * Q ^ 5)) + Q * (2 / (64 * Q ^ 5))) = 1 / (16 * Q ^ 3) := by
      field_simp [hQ_pos.ne']
      ring
    have hpow : 16 * Q ^ 2 ≤ 16 * Q ^ 3 := by
      have : Q ^ 2 ≤ Q ^ 3 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right hQ2_pos.le hQ_ge1
      linarith
    have hle16 : 1 / (16 * Q ^ 3) ≤ 1 / (16 * Q ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) hQ2_pos) hpow
    calc |Q * ((u 0 : ℝ) * err0 + (u 1 : ℝ) * err1)|
        ≤ Q * (Q * (2 / (64 * Q ^ 5)) + Q * (2 / (64 * Q ^ 5))) :=
          htri.trans (mul_le_mul_of_nonneg_left hsum_bd hQ_pos.le)
      _ = 1 / (16 * Q ^ 3) := hcalc
      _ ≤ 1 / (16 * Q ^ 2) := hle16
  have hdecomp : Q * (∑ i, mVec i * (u i : ℝ) - (t : ℝ)) =
      ((↑((Q_nat : ℤ) * u 2) : ℝ) * Real.sqrt 2 -
        (↑((Q_nat : ℤ) * t - (u 0 * P0_full + u 1 * P1_full)) : ℝ)) +
      Q * ((u 0 : ℝ) * err0 + (u 1 : ℝ) * err1) := by
    rw [mul_sub, hsum_split]
    push_cast
    ring
  have hQ_abs : 3 / (16 * Q ^ 2) ≤ Q * |∑ i, mVec i * (u i : ℝ) - (t : ℝ)| := by
    have h1 : |Q * (∑ i, mVec i * (u i : ℝ) - (t : ℝ))| =
        Q * |∑ i, mVec i * (u i : ℝ) - (t : ℝ)| := by
      rw [abs_mul, abs_of_pos hQ_pos]
    have h2 := abs_sub_abs_le_abs_sub
      ((↑((Q_nat : ℤ) * u 2) : ℝ) * Real.sqrt 2 -
        (↑((Q_nat : ℤ) * t - (u 0 * P0_full + u 1 * P1_full)) : ℝ))
      (-(Q * ((u 0 : ℝ) * err0 + (u 1 : ℝ) * err1)))
    rw [sub_neg_eq_add, ← hdecomp, h1, abs_neg] at h2
    have hfrac : 1 / (4 * Q ^ 2) - 1 / (16 * Q ^ 2) = 3 / (16 * Q ^ 2) := by
      field_simp [hQ_pos.ne']
      ring
    linarith
  rw [div_le_iff₀' (mul_pos (by norm_num) hQ3_pos)]
  have hmul : (16 * Q ^ 2) * (3 / (16 * Q ^ 2)) ≤
      (16 * Q ^ 2) * (Q * |∑ i, mVec i * (u i : ℝ) - (t : ℝ)|) :=
    mul_le_mul_of_nonneg_left hQ_abs (mul_nonneg (by norm_num) hQ2_pos.le)
  have heq : (16 * Q ^ 2) * (3 / (16 * Q ^ 2)) = 3 := by
    field_simp [hQ_pos.ne']
  linarith [show (16 * Q ^ 3) * |∑ i, mVec i * (u i : ℝ) - (t : ℝ)| =
    (16 * Q ^ 2) * (Q * |∑ i, mVec i * (u i : ℝ) - (t : ℝ)|) from by ring]

lemma beaten_even_case (u : Fin 3 → ℤ) (hu2 : u 2 ≠ 0) (M k : ℕ)
    (hu0_le : |(u 0 : ℝ)| ≤ (M : ℝ)) (hu1_le : |(u 1 : ℝ)| ≤ (M : ℝ)) (hu2_le : |(u 2 : ℝ)| ≤ (M : ℝ))
    (hM_sq_le : (M : ℤ) ^ 2 ≤ OMA.S_mo_195475.lengthSq u)
    (hqn_le_M : q (2 * k) ≤ M) (hM_lt_qn1 : M < q (2 * k + 1)) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      OMA.S_mo_195475.lengthSq v ≤ OMA.S_mo_195475.lengthSq u ∧
      OMA.S_mo_195475.approximationError mVec v < OMA.S_mo_195475.approximationError mVec u := by
  have hM_lt_qn1_R : (M : ℝ) < (q (2 * k + 1) : ℝ) := by exact_mod_cast hM_lt_qn1
  have hQ_pos : 0 < (q (2 * k + 1) : ℝ) := q_pos_real _
  have hQ_ge1 : 1 ≤ (q (2 * k + 1) : ℝ) := q_ge_one_real _
  rcases q_mul_m0_part_int (k := k + 1) (b := 2 * k + 1) (fun j hj => by omega) with ⟨P₀, hP₀⟩
  rcases q_mul_m1_part_int (k := k) (b := 2 * k) (fun j hj => by omega) with ⟨P₁, hP₁⟩
  rcases q_dvd_of_le (by omega : 2 * k ≤ 2 * k + 1) with ⟨D_nat, hD⟩
  set D : ℤ := (D_nat : ℤ)
  have hD_real : (q (2 * k + 1) : ℝ) = (D : ℝ) * (q (2 * k) : ℝ) := by
    have h1 : q (2 * k + 1) = D_nat * q (2 * k) := by rw [hD, mul_comm]
    dsimp only [D]
    exact_mod_cast h1
  have hP₁_scaled : (q (2 * k + 1) : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 2)) =
      ((D * P₁ : ℤ) : ℝ) := by
    rw [hD_real, mul_assoc, hP₁]
    push_cast
    ring
  have hdelta_le : delta (k + 1) ≤ 2 / (64 * (q (2 * k + 1) : ℝ) ^ 5) := by
    have h1 := delta_le (k + 1)
    have h2 : (q (2 * k + 2) : ℝ) ≤ (q (2 * (k + 1) + 1) : ℝ) := by
      exact_mod_cast q_mono (by omega : 2 * k + 2 ≤ 2 * (k + 1) + 1)
    rw [← q_succ_real (2 * k + 1)]
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (q_pos_real _) h2)
  have heta_le : eta k ≤ 2 / (64 * (q (2 * k + 1) : ℝ) ^ 5) := by
    rw [← q_succ_real (2 * k + 1)]
    exact eta_le k
  have hsum_split : (q (2 * k + 1) : ℝ) * (∑ i, mVec i * (u i : ℝ)) =
      (u 0 : ℝ) * (P₀ : ℝ) + (u 1 : ℝ) * ((D * P₁ : ℤ) : ℝ) +
      (q (2 * k + 1) : ℝ) * ((u 2 : ℝ) * Real.sqrt 2) +
      (q (2 * k + 1) : ℝ) * ((u 0 : ℝ) * delta (k + 1) + (u 1 : ℝ) * eta k) := by
    rw [sum_mVec_three, m0_split (k + 1), m1_split k]
    have h1 : (q (2 * k + 1) : ℝ) * ((u 0 : ℝ) * (∑ j ∈ Finset.range (k + 1), term (2 * j + 1))) =
        (u 0 : ℝ) * (P₀ : ℝ) := by
      calc (q (2 * k + 1) : ℝ) * ((u 0 : ℝ) * (∑ j ∈ Finset.range (k + 1), term (2 * j + 1)))
          = (u 0 : ℝ) * ((q (2 * k + 1) : ℝ) * ∑ j ∈ Finset.range (k + 1), term (2 * j + 1)) := by ring
        _ = (u 0 : ℝ) * (P₀ : ℝ) := by rw [hP₀]
    have h2 : (q (2 * k + 1) : ℝ) * ((u 1 : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 2))) =
        (u 1 : ℝ) * ((D * P₁ : ℤ) : ℝ) := by
      calc (q (2 * k + 1) : ℝ) * ((u 1 : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 2)))
          = (u 1 : ℝ) * ((q (2 * k + 1) : ℝ) * ∑ j ∈ Finset.range k, term (2 * j + 2)) := by ring
        _ = (u 1 : ℝ) * ((D * P₁ : ℤ) : ℝ) := by rw [hP₁_scaled]
    linarith
  have hu_lower : 3 / (16 * (q (2 * k + 1) : ℝ) ^ 3) ≤ OMA.S_mo_195475.approximationError mVec u :=
    u_lower_of_approx u hu2 (q (2 * k + 1)) (q_pos _) P₀ (D * P₁) (delta (k + 1)) (eta k)
      (hu0_le.trans hM_lt_qn1_R.le) (hu1_le.trans hM_lt_qn1_R.le) (hu2_le.trans hM_lt_qn1_R.le)
      (delta_pos _) (eta_pos _) hdelta_le heta_le hsum_split
  let v : Fin 3 → ℤ := ![0, (q (2 * k) : ℤ), 0]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv0
    have hv1 : v 1 = 0 := congr_fun hv0 1
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero] at hv1
    have : (q (2 * k) : ℤ) ≠ 0 := by exact_mod_cast (q_pos (2 * k)).ne'
    exact this hv1
  · rw [lengthSq_three]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
    have hle : (q (2 * k) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hqn_le_M
    have hsq : (q (2 * k) : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 :=
      pow_le_pow_left₀ (by exact_mod_cast (q_pos (2 * k)).le) hle 2
    exact hsq.trans hM_sq_le
  · have hv_err : OMA.S_mo_195475.approximationError mVec v ≤ 1 / (32 * (q (2 * k + 1) : ℝ) ^ 3) := by
      have h1 := approxError_le_abs v P₁
      have hsum_v : ∑ i, mVec i * (v i : ℝ) = (q (2 * k) : ℝ) * m1 := by
        rw [sum_mVec_three]
        simp [v]
      rw [hsum_v, m1_split k, mul_add, hP₁, add_sub_cancel_left] at h1
      have hpos_v : 0 < (q (2 * k) : ℝ) * eta k := mul_pos (q_pos_real _) (eta_pos _)
      rw [abs_of_pos hpos_v] at h1
      have hq2k_le : (q (2 * k) : ℝ) ≤ (q (2 * k + 1) : ℝ) := by
        exact_mod_cast q_mono (by omega : 2 * k ≤ 2 * k + 1)
      have hq22 : (q (2 * k + 2) : ℝ) = 64 * (q (2 * k + 1) : ℝ) ^ 5 := q_succ_real (2 * k + 1)
      have h2 : (q (2 * k) : ℝ) * eta k ≤ (q (2 * k + 1) : ℝ) * (2 / (64 * (q (2 * k + 1) : ℝ) ^ 5)) := by
        rw [← hq22]
        exact mul_le_mul hq2k_le (eta_le k) (eta_pos k).le hQ_pos.le
      have h3 : (q (2 * k + 1) : ℝ) * (2 / (64 * (q (2 * k + 1) : ℝ) ^ 5)) =
          1 / (32 * (q (2 * k + 1) : ℝ) ^ 4) := by
        field_simp [hQ_pos.ne']; ring
      have h4 : 1 / (32 * (q (2 * k + 1) : ℝ) ^ 4) ≤ 1 / (32 * (q (2 * k + 1) : ℝ) ^ 3) := by
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) (pow_pos hQ_pos 3)) ?_
        have : (q (2 * k + 1) : ℝ) ^ 3 ≤ (q (2 * k + 1) : ℝ) ^ 4 := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (pow_nonneg hQ_pos.le 3) hQ_ge1
        linarith
      linarith
    have hlt : 1 / (32 * (q (2 * k + 1) : ℝ) ^ 3) < 3 / (16 * (q (2 * k + 1) : ℝ) ^ 3) := by
      have hpow3 : 0 < (q (2 * k + 1) : ℝ) ^ 3 := pow_pos hQ_pos 3
      rw [div_lt_div_iff₀ (mul_pos (by norm_num) hpow3) (mul_pos (by norm_num) hpow3)]
      linarith
    exact hv_err.trans_lt (hlt.trans_le hu_lower)

lemma beaten_odd_case (u : Fin 3 → ℤ) (hu2 : u 2 ≠ 0) (M k : ℕ)
    (hu0_le : |(u 0 : ℝ)| ≤ (M : ℝ)) (hu1_le : |(u 1 : ℝ)| ≤ (M : ℝ)) (hu2_le : |(u 2 : ℝ)| ≤ (M : ℝ))
    (hM_sq_le : (M : ℤ) ^ 2 ≤ OMA.S_mo_195475.lengthSq u)
    (hqn_le_M : q (2 * k + 1) ≤ M) (hM_lt_qn1 : M < q (2 * k + 2)) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      OMA.S_mo_195475.lengthSq v ≤ OMA.S_mo_195475.lengthSq u ∧
      OMA.S_mo_195475.approximationError mVec v < OMA.S_mo_195475.approximationError mVec u := by
  have hM_lt_qn1_R : (M : ℝ) < (q (2 * k + 2) : ℝ) := by exact_mod_cast hM_lt_qn1
  have hQ_pos : 0 < (q (2 * k + 2) : ℝ) := q_pos_real _
  have hQ_ge1 : 1 ≤ (q (2 * k + 2) : ℝ) := q_ge_one_real _
  rcases q_mul_m0_part_int (k := k + 1) (b := 2 * k + 1) (fun j hj => by omega) with ⟨P₀, hP₀⟩
  rcases q_mul_m1_part_int (k := k + 1) (b := 2 * k + 2) (fun j hj => by omega) with ⟨P₁, hP₁⟩
  rcases q_dvd_of_le (by omega : 2 * k + 1 ≤ 2 * k + 2) with ⟨D_nat, hD⟩
  set D : ℤ := (D_nat : ℤ)
  have hD_real : (q (2 * k + 2) : ℝ) = (D : ℝ) * (q (2 * k + 1) : ℝ) := by
    have h1 : q (2 * k + 2) = D_nat * q (2 * k + 1) := by rw [hD, mul_comm]
    dsimp only [D]
    exact_mod_cast h1
  have hP₀_scaled : (q (2 * k + 2) : ℝ) * (∑ j ∈ Finset.range (k + 1), term (2 * j + 1)) =
      ((D * P₀ : ℤ) : ℝ) := by
    rw [hD_real, mul_assoc, hP₀]
    push_cast
    ring
  have hdelta_le : delta (k + 1) ≤ 2 / (64 * (q (2 * k + 2) : ℝ) ^ 5) := by
    have h1 := delta_le (k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 from by omega, q_succ_real (2 * k + 2)] at h1
    exact h1
  have heta_le : eta (k + 1) ≤ 2 / (64 * (q (2 * k + 2) : ℝ) ^ 5) := by
    have h1 := eta_le (k + 1)
    have h2 : (q (2 * k + 3) : ℝ) ≤ (q (2 * (k + 1) + 2) : ℝ) := by
      exact_mod_cast q_mono (by omega : 2 * k + 3 ≤ 2 * (k + 1) + 2)
    rw [← q_succ_real (2 * k + 2)]
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (q_pos_real _) h2)
  have hsum_split : (q (2 * k + 2) : ℝ) * (∑ i, mVec i * (u i : ℝ)) =
      (u 0 : ℝ) * ((D * P₀ : ℤ) : ℝ) + (u 1 : ℝ) * (P₁ : ℝ) +
      (q (2 * k + 2) : ℝ) * ((u 2 : ℝ) * Real.sqrt 2) +
      (q (2 * k + 2) : ℝ) * ((u 0 : ℝ) * delta (k + 1) + (u 1 : ℝ) * eta (k + 1)) := by
    rw [sum_mVec_three, m0_split (k + 1), m1_split (k + 1)]
    have h1 : (q (2 * k + 2) : ℝ) * ((u 0 : ℝ) * (∑ j ∈ Finset.range (k + 1), term (2 * j + 1))) =
        (u 0 : ℝ) * ((D * P₀ : ℤ) : ℝ) := by
      calc (q (2 * k + 2) : ℝ) * ((u 0 : ℝ) * (∑ j ∈ Finset.range (k + 1), term (2 * j + 1)))
          = (u 0 : ℝ) * ((q (2 * k + 2) : ℝ) * ∑ j ∈ Finset.range (k + 1), term (2 * j + 1)) := by ring
        _ = (u 0 : ℝ) * ((D * P₀ : ℤ) : ℝ) := by rw [hP₀_scaled]
    have h2 : (q (2 * k + 2) : ℝ) * ((u 1 : ℝ) * (∑ j ∈ Finset.range (k + 1), term (2 * j + 2))) =
        (u 1 : ℝ) * (P₁ : ℝ) := by
      calc (q (2 * k + 2) : ℝ) * ((u 1 : ℝ) * (∑ j ∈ Finset.range (k + 1), term (2 * j + 2)))
          = (u 1 : ℝ) * ((q (2 * k + 2) : ℝ) * ∑ j ∈ Finset.range (k + 1), term (2 * j + 2)) := by ring
        _ = (u 1 : ℝ) * (P₁ : ℝ) := by rw [hP₁]
    linarith
  have hu_lower : 3 / (16 * (q (2 * k + 2) : ℝ) ^ 3) ≤ OMA.S_mo_195475.approximationError mVec u :=
    u_lower_of_approx u hu2 (q (2 * k + 2)) (q_pos _) (D * P₀) P₁ (delta (k + 1)) (eta (k + 1))
      (hu0_le.trans hM_lt_qn1_R.le) (hu1_le.trans hM_lt_qn1_R.le) (hu2_le.trans hM_lt_qn1_R.le)
      (delta_pos _) (eta_pos _) hdelta_le heta_le hsum_split
  let v : Fin 3 → ℤ := ![(q (2 * k + 1) : ℤ), 0, 0]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv0
    have hv1 : v 0 = 0 := congr_fun hv0 0
    simp only [v, Matrix.cons_val_zero] at hv1
    have : (q (2 * k + 1) : ℤ) ≠ 0 := by exact_mod_cast (q_pos (2 * k + 1)).ne'
    exact this hv1
  · rw [lengthSq_three]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hle : (q (2 * k + 1) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hqn_le_M
    have hsq : (q (2 * k + 1) : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 :=
      pow_le_pow_left₀ (by exact_mod_cast (q_pos (2 * k + 1)).le) hle 2
    exact hsq.trans hM_sq_le
  · have hv_err : OMA.S_mo_195475.approximationError mVec v ≤ 1 / (32 * (q (2 * k + 2) : ℝ) ^ 3) := by
      have h1 := approxError_le_abs v P₀
      have hsum_v : ∑ i, mVec i * (v i : ℝ) = (q (2 * k + 1) : ℝ) * m0 := by
        rw [sum_mVec_three]
        simp [v]
      rw [hsum_v, m0_split (k + 1), mul_add, hP₀, add_sub_cancel_left] at h1
      have hpos_v : 0 < (q (2 * k + 1) : ℝ) * delta (k + 1) := mul_pos (q_pos_real _) (delta_pos _)
      rw [abs_of_pos hpos_v] at h1
      have hq2k_le : (q (2 * k + 1) : ℝ) ≤ (q (2 * k + 2) : ℝ) := by
        exact_mod_cast q_mono (by omega : 2 * k + 1 ≤ 2 * k + 2)
      have h2 : (q (2 * k + 1) : ℝ) * delta (k + 1) ≤
          (q (2 * k + 2) : ℝ) * (2 / (64 * (q (2 * k + 2) : ℝ) ^ 5)) :=
        mul_le_mul hq2k_le hdelta_le (delta_pos _).le hQ_pos.le
      have h3 : (q (2 * k + 2) : ℝ) * (2 / (64 * (q (2 * k + 2) : ℝ) ^ 5)) =
          1 / (32 * (q (2 * k + 2) : ℝ) ^ 4) := by
        field_simp [hQ_pos.ne']; ring
      have h4 : 1 / (32 * (q (2 * k + 2) : ℝ) ^ 4) ≤ 1 / (32 * (q (2 * k + 2) : ℝ) ^ 3) := by
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) (pow_pos hQ_pos 3)) ?_
        have : (q (2 * k + 2) : ℝ) ^ 3 ≤ (q (2 * k + 2) : ℝ) ^ 4 := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (pow_nonneg hQ_pos.le 3) hQ_ge1
        linarith
      linarith
    have hlt : 1 / (32 * (q (2 * k + 2) : ℝ) ^ 3) < 3 / (16 * (q (2 * k + 2) : ℝ) ^ 3) := by
      have hpow3 : 0 < (q (2 * k + 2) : ℝ) ^ 3 := pow_pos hQ_pos 3
      rw [div_lt_div_iff₀ (mul_pos (by norm_num) hpow3) (mul_pos (by norm_num) hpow3)]
      linarith
    exact hv_err.trans_lt (hlt.trans_le hu_lower)

lemma beaten_if_last_ne_zero (u : Fin 3 → ℤ) (hu2 : u 2 ≠ 0) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      OMA.S_mo_195475.lengthSq v ≤ OMA.S_mo_195475.lengthSq u ∧
      OMA.S_mo_195475.approximationError mVec v < OMA.S_mo_195475.approximationError mVec u := by
  set M : ℕ := max (u 0).natAbs (max (u 1).natAbs (u 2).natAbs)
  have hu0_le : |(u 0 : ℝ)| ≤ (M : ℝ) := abs_cast_le_of_natAbs_le (le_max_left _ _)
  have hu1_le : |(u 1 : ℝ)| ≤ (M : ℝ) := abs_cast_le_of_natAbs_le (le_trans (le_max_left _ _) (le_max_right _ _))
  have hu2_le : |(u 2 : ℝ)| ≤ (M : ℝ) := abs_cast_le_of_natAbs_le (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_sq_le : (M : ℤ) ^ 2 ≤ OMA.S_mo_195475.lengthSq u := by
    rw [lengthSq_three]
    have h0 : 0 ≤ u 0 ^ 2 := sq_nonneg _
    have h1 : 0 ≤ u 1 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ u 2 ^ 2 := sq_nonneg _
    have hsq0 : ((u 0).natAbs : ℤ) ^ 2 = u 0 ^ 2 := Int.natAbs_sq (u 0)
    have hsq1 : ((u 1).natAbs : ℤ) ^ 2 = u 1 ^ 2 := Int.natAbs_sq (u 1)
    have hsq2 : ((u 2).natAbs : ℤ) ^ 2 = u 2 ^ 2 := Int.natAbs_sq (u 2)
    rcases le_max_iff.mp (le_rfl : M ≤ M) with h_eq0 | h_rest
    · have hle : (M : ℤ) ≤ ((u 0).natAbs : ℤ) := by exact_mod_cast h_eq0
      have : (M : ℤ) ^ 2 ≤ u 0 ^ 2 := by rw [← hsq0]; exact pow_le_pow_left₀ (by positivity) hle 2
      linarith
    · rcases le_max_iff.mp h_rest with h_eq1 | h_eq2
      · have hle : (M : ℤ) ≤ ((u 1).natAbs : ℤ) := by exact_mod_cast h_eq1
        have : (M : ℤ) ^ 2 ≤ u 1 ^ 2 := by rw [← hsq1]; exact pow_le_pow_left₀ (by positivity) hle 2
        linarith
      · have hle : (M : ℤ) ≤ ((u 2).natAbs : ℤ) := by exact_mod_cast h_eq2
        have : (M : ℤ) ^ 2 ≤ u 2 ^ 2 := by rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hle 2
        linarith
  have hex : ∃ r : ℕ, M < q r :=
    ⟨M + 1, lt_of_lt_of_le (Nat.lt_succ_self M) (le_q_self (M + 1))⟩
  classical
  set r : ℕ := Nat.find hex
  have hr_spec : M < q r := Nat.find_spec hex
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, q_zero] at hr_spec
    have hM1 : 1 ≤ (u 2).natAbs := Int.natAbs_pos.mpr hu2
    have hM2 : 1 ≤ M := hM1.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  set n : ℕ := r - 1
  have hn_succ : n + 1 = r := Nat.sub_add_cancel hr_pos
  have hM_lt_qn1 : M < q (n + 1) := by rwa [hn_succ]
  have hqn_le_M : q n ≤ M := not_lt.mp (Nat.find_min hex (by omega : n < r))
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hnk : n = 2 * k := by omega
    rw [hnk] at hqn_le_M hM_lt_qn1
    exact beaten_even_case u hu2 M k hu0_le hu1_le hu2_le hM_sq_le hqn_le_M hM_lt_qn1
  · have hnk : n = 2 * k + 1 := by omega
    rw [hnk] at hqn_le_M hM_lt_qn1
    exact beaten_odd_case u hu2 M k hu0_le hu1_le hu2_le hM_sq_le hqn_le_M hM_lt_qn1

lemma last_eq_zero_of_isBest (u : Fin 3 → ℤ) (hu : OMA.S_mo_195475.IsBest mVec u) :
    u (Fin.last 2) = 0 := by
  by_contra hu2
  rcases beaten_if_last_ne_zero u hu2 with ⟨v, hv0, hvlen, hverr⟩
  have hle := hu.2 v hv0 hvlen
  linarith

lemma indep_z1_eq_zero (z0 z1 z2 : ℤ) (hsum : (z0 : ℝ) + (z1 : ℝ) * m0 + (z2 : ℝ) * m1 = 0) :
    z1 = 0 := by
  by_contra h1
  set k : ℕ := max z1.natAbs z2.natAbs
  have hz1_ge1 : (1 : ℝ) ≤ |(z1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
  have hz1_le_k : |(z1 : ℝ)| ≤ (k : ℝ) := abs_cast_le_of_natAbs_le (le_max_left _ _)
  have hz2_le_k : |(z2 : ℝ)| ≤ (k : ℝ) := abs_cast_le_of_natAbs_le (le_max_right _ _)
  have hk_le_Q : (k : ℝ) ≤ (q (2 * k) : ℝ) := by
    exact_mod_cast (le_q_self k).trans (q_mono (by omega : k ≤ 2 * k))
  have hQ_pos : 0 < (q (2 * k) : ℝ) := q_pos_real _
  have hQ_ge1 : 1 ≤ (q (2 * k) : ℝ) := q_ge_one_real _
  rcases q_mul_m0_part_int (k := k) (b := 2 * k) (fun j hj => by omega) with ⟨P₀, hP₀⟩
  rcases q_mul_m1_part_int (k := k) (b := 2 * k) (fun j hj => by omega) with ⟨P₁, hP₁⟩
  let N : ℤ := -((q (2 * k) : ℤ) * z0 + z1 * P₀ + z2 * P₁)
  let R : ℝ := (z1 : ℝ) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ)) +
    ((q (2 * k) : ℝ) * (z1 : ℝ) * delta (k + 1) + (q (2 * k) : ℝ) * (z2 : ℝ) * eta k)
  have hRN : R = (N : ℝ) := by
    have h0 : (q (2 * k) : ℝ) * ((z0 : ℝ) + (z1 : ℝ) * m0 + (z2 : ℝ) * m1) = 0 := by
      rw [hsum, mul_zero]
    rw [m0_split k, delta_eq_term_add k, m1_split k] at h0
    have hterm : (q (2 * k) : ℝ) * term (2 * k + 1) = (q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ) := by
      rw [term_eq_inv_q]; ring
    have hpart0 : (q (2 * k) : ℝ) * ((z1 : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 1))) =
        (z1 : ℝ) * (P₀ : ℝ) := by
      calc (q (2 * k) : ℝ) * ((z1 : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 1)))
          = (z1 : ℝ) * ((q (2 * k) : ℝ) * ∑ j ∈ Finset.range k, term (2 * j + 1)) := by ring
        _ = (z1 : ℝ) * (P₀ : ℝ) := by rw [hP₀]
    have hpart1 : (q (2 * k) : ℝ) * ((z2 : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 2))) =
        (z2 : ℝ) * (P₁ : ℝ) := by
      calc (q (2 * k) : ℝ) * ((z2 : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 2)))
          = (z2 : ℝ) * ((q (2 * k) : ℝ) * ∑ j ∈ Finset.range k, term (2 * j + 2)) := by ring
        _ = (z2 : ℝ) * (P₁ : ℝ) := by rw [hP₁]
    have h0' : (q (2 * k) : ℝ) * (z0 : ℝ) + (z1 : ℝ) * (P₀ : ℝ) + (z2 : ℝ) * (P₁ : ℝ) + R = 0 := by
      dsimp only [R]
      calc (q (2 * k) : ℝ) * (z0 : ℝ) + (z1 : ℝ) * (P₀ : ℝ) + (z2 : ℝ) * (P₁ : ℝ) +
          ((z1 : ℝ) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ)) +
            ((q (2 * k) : ℝ) * (z1 : ℝ) * delta (k + 1) + (q (2 * k) : ℝ) * (z2 : ℝ) * eta k))
          = (q (2 * k) : ℝ) * ((z0 : ℝ) + (z1 : ℝ) * ((∑ j ∈ Finset.range k, term (2 * j + 1)) +
              (term (2 * k + 1) + delta (k + 1))) +
              (z2 : ℝ) * ((∑ j ∈ Finset.range k, term (2 * j + 2)) + eta k)) := by
            rw [← hpart0, ← hpart1, ← hterm]; ring
        _ = 0 := h0
    dsimp only [N]
    push_cast
    linarith
  have hpert : |(q (2 * k) : ℝ) * (z1 : ℝ) * delta (k + 1) + (q (2 * k) : ℝ) * (z2 : ℝ) * eta k| ≤
      (1 / 16 : ℝ) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ)) := by
    have hq21_pos : (0 : ℝ) < (q (2 * k + 1) : ℝ) := q_pos_real _
    have hq22 : (q (2 * k + 2) : ℝ) = 64 * (q (2 * k + 1) : ℝ) ^ 5 := q_succ_real (2 * k + 1)
    have hQ_le_q21 : (q (2 * k) : ℝ) ≤ (q (2 * k + 1) : ℝ) := by
      exact_mod_cast q_mono (by omega : 2 * k ≤ 2 * k + 1)
    have hq22_ge : 64 * (q (2 * k + 1) : ℝ) * (q (2 * k) : ℝ) ^ 4 ≤ (q (2 * k + 2) : ℝ) := by
      rw [hq22]
      have hpow : (q (2 * k) : ℝ) ^ 4 ≤ (q (2 * k + 1) : ℝ) ^ 4 :=
        pow_le_pow_left₀ hQ_pos.le hQ_le_q21 4
      nlinarith [hq21_pos]
    have hdelta_le : delta (k + 1) ≤ 2 / (q (2 * k + 2) : ℝ) := by
      have h1 := delta_le (k + 1)
      have h2 : (q (2 * k + 2) : ℝ) ≤ (q (2 * (k + 1) + 1) : ℝ) := by
        exact_mod_cast q_mono (by omega : 2 * k + 2 ≤ 2 * (k + 1) + 1)
      exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (q_pos_real _) h2)
    have heta_le : eta k ≤ 2 / (q (2 * k + 2) : ℝ) := eta_le k
    have htri : |(q (2 * k) : ℝ) * (z1 : ℝ) * delta (k + 1) + (q (2 * k) : ℝ) * (z2 : ℝ) * eta k| ≤
        (q (2 * k) : ℝ) * |(z1 : ℝ)| * delta (k + 1) + (q (2 * k) : ℝ) * |(z2 : ℝ)| * eta k := by
      calc |(q (2 * k) : ℝ) * (z1 : ℝ) * delta (k + 1) + (q (2 * k) : ℝ) * (z2 : ℝ) * eta k|
          ≤ |(q (2 * k) : ℝ) * (z1 : ℝ) * delta (k + 1)| + |(q (2 * k) : ℝ) * (z2 : ℝ) * eta k| :=
            abs_add_le _ _
        _ = (q (2 * k) : ℝ) * |(z1 : ℝ)| * delta (k + 1) + (q (2 * k) : ℝ) * |(z2 : ℝ)| * eta k := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hQ_pos,
            abs_of_pos (delta_pos _), abs_of_pos (eta_pos _)]
    have hz1Q : |(z1 : ℝ)| ≤ (q (2 * k) : ℝ) := hz1_le_k.trans hk_le_Q
    have hz2Q : |(z2 : ℝ)| ≤ (q (2 * k) : ℝ) := hz2_le_k.trans hk_le_Q
    have h1 : (q (2 * k) : ℝ) * |(z1 : ℝ)| * delta (k + 1) ≤
        (q (2 * k) : ℝ) * (q (2 * k) : ℝ) * (2 / (q (2 * k + 2) : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz1Q hQ_pos.le) hdelta_le (delta_pos _).le (by positivity)
    have h2 : (q (2 * k) : ℝ) * |(z2 : ℝ)| * eta k ≤
        (q (2 * k) : ℝ) * (q (2 * k) : ℝ) * (2 / (q (2 * k + 2) : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz2Q hQ_pos.le) heta_le (eta_pos _).le (by positivity)
    have h3 : (q (2 * k) : ℝ) * (q (2 * k) : ℝ) * (2 / (q (2 * k + 2) : ℝ)) +
        (q (2 * k) : ℝ) * (q (2 * k) : ℝ) * (2 / (q (2 * k + 2) : ℝ)) =
        4 * (q (2 * k) : ℝ) ^ 2 / (q (2 * k + 2) : ℝ) := by ring
    have h4 : 4 * (q (2 * k) : ℝ) ^ 2 / (q (2 * k + 2) : ℝ) ≤
        4 * (q (2 * k) : ℝ) ^ 2 / (64 * (q (2 * k + 1) : ℝ) * (q (2 * k) : ℝ) ^ 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hq22_ge
    have hsimp : 4 * (q (2 * k) : ℝ) ^ 2 / (64 * (q (2 * k + 1) : ℝ) * (q (2 * k) : ℝ) ^ 4) =
        (1 / (16 * (q (2 * k) : ℝ) ^ 3)) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ)) := by
      field_simp [hQ_pos.ne', hq21_pos.ne']; ring
    have h16 : (1 / (16 * (q (2 * k) : ℝ) ^ 3)) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ)) ≤
        (1 / 16 : ℝ) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hQ_pos.le hq21_pos.le)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ zero_le_one hQ_ge1 3]
    linarith
  have hmain_lo : (q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ) ≤
      |(z1 : ℝ) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ))| := by
    rw [abs_mul, abs_of_pos (div_pos hQ_pos (q_pos_real _))]
    exact le_mul_of_one_le_left (div_pos hQ_pos (q_pos_real _)).le hz1_ge1
  have hmain_hi : |(z1 : ℝ) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ))| ≤ (1 / 64 : ℝ) := by
    rw [abs_mul, abs_of_pos (div_pos hQ_pos (q_pos_real _))]
    have hz1Q : |(z1 : ℝ)| ≤ (q (2 * k) : ℝ) := hz1_le_k.trans hk_le_Q
    have hq21 : (q (2 * k + 1) : ℝ) = 64 * (q (2 * k) : ℝ) ^ 5 := q_succ_real (2 * k)
    calc |(z1 : ℝ)| * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ))
        ≤ (q (2 * k) : ℝ) * ((q (2 * k) : ℝ) / (64 * (q (2 * k) : ℝ) ^ 5)) := by
          rw [← hq21]
          exact mul_le_mul_of_nonneg_right hz1Q (div_pos hQ_pos (q_pos_real _)).le
      _ = 1 / (64 * (q (2 * k) : ℝ) ^ 3) := by field_simp [hQ_pos.ne']
      _ ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [pow_le_pow_left₀ zero_le_one hQ_ge1 3]
  have hR_pos : 0 < |R| := by
    have hsub := abs_sub_abs_le_abs_sub
      ((z1 : ℝ) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ)))
      (-((q (2 * k) : ℝ) * (z1 : ℝ) * delta (k + 1) + (q (2 * k) : ℝ) * (z2 : ℝ) * eta k))
    rw [sub_neg_eq_add, abs_neg] at hsub
    have hpos_q : 0 < (q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ) := div_pos hQ_pos (q_pos_real _)
    change |(z1 : ℝ) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ))| -
        |(q (2 * k) : ℝ) * (z1 : ℝ) * delta (k + 1) + (q (2 * k) : ℝ) * (z2 : ℝ) * eta k| ≤ |R| at hsub
    linarith
  have hR_lt1 : |R| < 1 := by
    have htri : |R| ≤ |(z1 : ℝ) * ((q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ))| +
        |(q (2 * k) : ℝ) * (z1 : ℝ) * delta (k + 1) + (q (2 * k) : ℝ) * (z2 : ℝ) * eta k| :=
      abs_add_le _ _
    have hQ_le_q21 : (q (2 * k) : ℝ) ≤ (q (2 * k + 1) : ℝ) := by
      exact_mod_cast q_mono (by omega : 2 * k ≤ 2 * k + 1)
    have hq_le1 : (q (2 * k) : ℝ) / (q (2 * k + 1) : ℝ) ≤ 1 :=
      (div_le_one (q_pos_real _)).mpr hQ_le_q21
    linarith
  rw [hRN] at hR_pos hR_lt1
  have hN_ne : N ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hR_pos
    linarith
  have hN_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN_ne
  linarith

lemma indep_z2_pert_bound (k : ℕ) (z2 : ℤ) (hz2Q : |(z2 : ℝ)| ≤ (q (2 * k + 1) : ℝ)) :
    |(q (2 * k + 1) : ℝ) * (z2 : ℝ) * eta (k + 1)| ≤
      (1 / 32 : ℝ) * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ)) := by
  set Q : ℝ := (q (2 * k + 1) : ℝ)
  set Q2 : ℝ := (q (2 * k + 2) : ℝ)
  have hQ_pos : 0 < Q := q_pos_real _
  have hQ_ge1 : 1 ≤ Q := q_ge_one_real _
  have hQ2_pos : 0 < Q2 := q_pos_real _
  have hQ3_pos : 0 < Q ^ 3 := pow_pos hQ_pos 3
  have hq23 : (q (2 * k + 3) : ℝ) = 64 * Q2 ^ 5 := q_succ_real (2 * k + 2)
  have hQ_le_Q2 : Q ≤ Q2 := by
    dsimp only [Q, Q2]
    exact Nat.cast_le.mpr (q_mono (by omega : 2 * k + 1 ≤ 2 * k + 2))
  have hq23_ge : 64 * Q2 * Q ^ 4 ≤ (q (2 * k + 3) : ℝ) := by
    rw [hq23]
    have hpow : Q ^ 4 ≤ Q2 ^ 4 := pow_le_pow_left₀ hQ_pos.le hQ_le_Q2 4
    have hmul : 64 * Q2 * Q ^ 4 ≤ 64 * Q2 * Q2 ^ 4 :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hQ2_pos.le)
    linarith [show 64 * Q2 * Q2 ^ 4 = 64 * Q2 ^ 5 from by ring]
  have heta_le : eta (k + 1) ≤ 2 / (q (2 * k + 3) : ℝ) := by
    have h1 := eta_le (k + 1)
    have h2 : (q (2 * k + 3) : ℝ) ≤ (q (2 * (k + 1) + 2) : ℝ) := by
      exact_mod_cast q_mono (by omega : 2 * k + 3 ≤ 2 * (k + 1) + 2)
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (q_pos_real _) h2)
  rw [abs_mul, abs_mul, abs_of_pos hQ_pos, abs_of_pos (eta_pos _)]
  have h1 : Q * |(z2 : ℝ)| * eta (k + 1) ≤ Q * Q * (2 / (q (2 * k + 3) : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hz2Q hQ_pos.le) heta_le (eta_pos _).le (mul_nonneg hQ_pos.le hQ_pos.le)
  have h2 : Q * Q * (2 / (q (2 * k + 3) : ℝ)) = 2 * Q ^ 2 / (q (2 * k + 3) : ℝ) := by ring
  have h3 : 2 * Q ^ 2 / (q (2 * k + 3) : ℝ) ≤ 2 * Q ^ 2 / (64 * Q2 * Q ^ 4) :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hQ_pos.le 2))
      (mul_pos (mul_pos (by norm_num) hQ2_pos) (pow_pos hQ_pos 4)) hq23_ge
  have hsimp : 2 * Q ^ 2 / (64 * Q2 * Q ^ 4) = (1 / (32 * Q ^ 3)) * (Q / Q2) := by
    field_simp [hQ_pos.ne', hQ2_pos.ne']
    ring
  have h32 : (1 / (32 * Q ^ 3)) * (Q / Q2) ≤ (1 / 32 : ℝ) * (Q / Q2) := by
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hQ_pos.le hQ2_pos.le)
    refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
    have : 1 ≤ Q ^ 3 := one_le_pow₀ hQ_ge1
    linarith
  linarith

lemma indep_z2_eq_zero (z0 z2 : ℤ) (hsum : (z0 : ℝ) + (z2 : ℝ) * m1 = 0) : z2 = 0 := by
  by_contra h2
  set k : ℕ := z2.natAbs
  have hz2_ge1 : (1 : ℝ) ≤ |(z2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
  have hz2_le_k : |(z2 : ℝ)| ≤ (k : ℝ) := abs_cast_le_of_natAbs_le le_rfl
  have hk_le_Q : (k : ℝ) ≤ (q (2 * k + 1) : ℝ) := by
    exact_mod_cast (le_q_self k).trans (q_mono (by omega : k ≤ 2 * k + 1))
  have hQ_pos : 0 < (q (2 * k + 1) : ℝ) := q_pos_real _
  have hQ_ge1 : 1 ≤ (q (2 * k + 1) : ℝ) := q_ge_one_real _
  rcases q_mul_m1_part_int (k := k) (b := 2 * k + 1) (fun j hj => by omega) with ⟨P₁, hP₁⟩
  let N : ℤ := -((q (2 * k + 1) : ℤ) * z0 + z2 * P₁)
  let R : ℝ := (z2 : ℝ) * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ)) +
    (q (2 * k + 1) : ℝ) * (z2 : ℝ) * eta (k + 1)
  have hRN : R = (N : ℝ) := by
    have h0 : (q (2 * k + 1) : ℝ) * ((z0 : ℝ) + (z2 : ℝ) * m1) = 0 := by
      rw [hsum, mul_zero]
    rw [m1_split k, eta_eq_term_add k] at h0
    have hterm : (q (2 * k + 1) : ℝ) * term (2 * k + 2) =
        (q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ) := by
      rw [term_eq_inv_q]; ring
    have hpart1 : (q (2 * k + 1) : ℝ) * ((z2 : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 2))) =
        (z2 : ℝ) * (P₁ : ℝ) := by
      calc (q (2 * k + 1) : ℝ) * ((z2 : ℝ) * (∑ j ∈ Finset.range k, term (2 * j + 2)))
          = (z2 : ℝ) * ((q (2 * k + 1) : ℝ) * ∑ j ∈ Finset.range k, term (2 * j + 2)) := by ring
        _ = (z2 : ℝ) * (P₁ : ℝ) := by rw [hP₁]
    have h0' : (q (2 * k + 1) : ℝ) * (z0 : ℝ) + (z2 : ℝ) * (P₁ : ℝ) + R = 0 := by
      dsimp only [R]
      calc (q (2 * k + 1) : ℝ) * (z0 : ℝ) + (z2 : ℝ) * (P₁ : ℝ) +
          ((z2 : ℝ) * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ)) +
            (q (2 * k + 1) : ℝ) * (z2 : ℝ) * eta (k + 1))
          = (q (2 * k + 1) : ℝ) * ((z0 : ℝ) + (z2 : ℝ) * ((∑ j ∈ Finset.range k, term (2 * j + 2)) +
              (term (2 * k + 2) + eta (k + 1)))) := by
            rw [← hpart1, ← hterm]; ring
        _ = 0 := h0
    dsimp only [N]
    push_cast
    linarith
  have hpert : |(q (2 * k + 1) : ℝ) * (z2 : ℝ) * eta (k + 1)| ≤
      (1 / 32 : ℝ) * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ)) :=
    indep_z2_pert_bound k z2 (hz2_le_k.trans hk_le_Q)
  have hmain_lo : (q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ) ≤
      |(z2 : ℝ) * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ))| := by
    rw [abs_mul, abs_of_pos (div_pos hQ_pos (q_pos_real _))]
    exact le_mul_of_one_le_left (div_pos hQ_pos (q_pos_real _)).le hz2_ge1
  have hmain_hi : |(z2 : ℝ) * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ))| ≤ (1 / 64 : ℝ) := by
    rw [abs_mul, abs_of_pos (div_pos hQ_pos (q_pos_real _))]
    have hz2Q : |(z2 : ℝ)| ≤ (q (2 * k + 1) : ℝ) := hz2_le_k.trans hk_le_Q
    have hq22 : (q (2 * k + 2) : ℝ) = 64 * (q (2 * k + 1) : ℝ) ^ 5 := q_succ_real (2 * k + 1)
    calc |(z2 : ℝ)| * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ))
        ≤ (q (2 * k + 1) : ℝ) * ((q (2 * k + 1) : ℝ) / (64 * (q (2 * k + 1) : ℝ) ^ 5)) := by
          rw [← hq22]
          exact mul_le_mul_of_nonneg_right hz2Q (div_pos hQ_pos (q_pos_real _)).le
      _ = 1 / (64 * (q (2 * k + 1) : ℝ) ^ 3) := by field_simp [hQ_pos.ne']
      _ ≤ 1 / 64 := by
        refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
        have : 1 ≤ (q (2 * k + 1) : ℝ) ^ 3 := one_le_pow₀ hQ_ge1
        linarith
  have hR_pos : 0 < |R| := by
    have hsub := abs_sub_abs_le_abs_sub
      ((z2 : ℝ) * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ)))
      (-((q (2 * k + 1) : ℝ) * (z2 : ℝ) * eta (k + 1)))
    rw [sub_neg_eq_add, abs_neg] at hsub
    have hpos_q : 0 < (q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ) := div_pos hQ_pos (q_pos_real _)
    change |(z2 : ℝ) * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ))| -
        |(q (2 * k + 1) : ℝ) * (z2 : ℝ) * eta (k + 1)| ≤ |R| at hsub
    linarith
  have hR_lt1 : |R| < 1 := by
    have htri : |R| ≤ |(z2 : ℝ) * ((q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ))| +
        |(q (2 * k + 1) : ℝ) * (z2 : ℝ) * eta (k + 1)| :=
      abs_add_le _ _
    have hQ_le_q22 : (q (2 * k + 1) : ℝ) ≤ (q (2 * k + 2) : ℝ) := by
      exact_mod_cast q_mono (by omega : 2 * k + 1 ≤ 2 * k + 2)
    have hq_le1 : (q (2 * k + 1) : ℝ) / (q (2 * k + 2) : ℝ) ≤ 1 :=
      (div_le_one (q_pos_real _)).mpr hQ_le_q22
    linarith
  rw [hRN] at hR_pos hR_lt1
  have hN_ne : N ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hR_pos
    linarith
  have hN_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN_ne
  linarith

lemma mVec_linearIndependent :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) mVec : Fin 4 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let D : ℕ := ∏ i : Fin 4, (g i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (g i).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let z : Fin 4 → ℤ := fun i => (g i).num * ((D / (g i).den : ℕ) : ℤ)
  have hz_eq : ∀ i : Fin 4, (z i : ℚ) = (D : ℚ) * g i := by
    intro i
    have hdvd : (g i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((g i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g i).den_pos.ne'
    calc (z i : ℚ)
        = ((g i).num : ℚ) * ((D / (g i).den : ℕ) : ℚ) := by push_cast [z]; rfl
      _ = ((g i).num : ℚ) * ((D : ℚ) / ((g i).den : ℚ)) := by rw [Nat.cast_div hdvd hden_ne]
      _ = (D : ℚ) * (((g i).num : ℚ) / ((g i).den : ℚ)) := by ring
      _ = (D : ℚ) * g i := by rw [Rat.num_div_den]
  have hsum_R : (z 0 : ℝ) + (z 1 : ℝ) * m0 + (z 2 : ℝ) * m1 + (z 3 : ℝ) * Real.sqrt 2 = 0 := by
    let f : Fin 4 → ℝ := Fin.cons (1 : ℝ) mVec
    have h0 : ∑ i : Fin 4, (z i : ℝ) * f i = 0 := by
      have h1 : ∑ i : Fin 4, ((D : ℚ) * g i) • f i = 0 := by
        have h2 : ∑ i : Fin 4, (D : ℚ) • (g i • f i) = 0 := by
          rw [← Finset.smul_sum]
          change (D : ℚ) • (∑ i : Fin 4, g i • (Fin.cons (1 : ℝ) mVec : Fin 4 → ℝ) i) = 0
          rw [hg, smul_zero]
        simpa [mul_smul] using h2
      have h3 : ∑ i : Fin 4, (z i : ℝ) * f i = ∑ i : Fin 4, ((D : ℚ) * g i) • f i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hz_eq i]
        simp [Algebra.smul_def]
      rwa [h3]
    rw [Fin.sum_univ_four] at h0
    change (z 0 : ℝ) * 1 + (z 1 : ℝ) * m0 + (z 2 : ℝ) * m1 + (z 3 : ℝ) * Real.sqrt 2 = 0 at h0
    linarith
  have hz3 : z 3 = 0 := by
    by_contra h3
    let u : Fin 3 → ℤ := ![z 1, z 2, z 3]
    rcases beaten_if_last_ne_zero u h3 with ⟨v, _, _, hverr⟩
    have herr0 : OMA.S_mo_195475.approximationError mVec u ≤ 0 := by
      have hle := approxError_le_abs u (-z 0)
      have hsum_u : ∑ i, mVec i * (u i : ℝ) = (z 1 : ℝ) * m0 + (z 2 : ℝ) * m1 + (z 3 : ℝ) * Real.sqrt 2 := by
        rw [sum_mVec_three]
        simp [u]
      rw [hsum_u] at hle
      have hdiff0 : (z 1 : ℝ) * m0 + (z 2 : ℝ) * m1 + (z 3 : ℝ) * Real.sqrt 2 - ((-z 0 : ℤ) : ℝ) = 0 := by
        push_cast; linarith
      rw [hdiff0, abs_zero] at hle
      exact hle
    have hnn : 0 ≤ OMA.S_mo_195475.approximationError mVec v := Metric.infDist_nonneg
    linarith
  have hsum_R3 : (z 0 : ℝ) + (z 1 : ℝ) * m0 + (z 2 : ℝ) * m1 = 0 := by
    rw [hz3] at hsum_R
    simpa using hsum_R
  have hz1 : z 1 = 0 := indep_z1_eq_zero (z 0) (z 1) (z 2) hsum_R3
  have hsum_R1 : (z 0 : ℝ) + (z 2 : ℝ) * m1 = 0 := by
    rw [hz1] at hsum_R3
    simpa using hsum_R3
  have hz2 : z 2 = 0 := indep_z2_eq_zero (z 0) (z 2) hsum_R1
  have hz0 : z 0 = 0 := by
    rw [hz2] at hsum_R1
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at hsum_R1
    exact hsum_R1
  intro i
  have hzi : z i = 0 := by
    fin_cases i
    · exact hz0
    · exact hz1
    · exact hz2
    · exact hz3
  have hmul0 : (D : ℚ) * g i = 0 := by
    rw [← hz_eq i, hzi, Int.cast_zero]
  exact (mul_eq_zero.mp hmul0).resolve_left hD_ne

end MO195475

theorem OMA.solution : type_of% @OMA.S_mo_195475.main :=
  ⟨2, MO195475.mVec, MO195475.mVec_linearIndependent, MO195475.last_eq_zero_of_isBest⟩
