import OMAStatements.S_mo_325814
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

open scoped BigOperators
open Finset
open OMA.S_mo_325814

namespace OMA.S_mo_325814.Proof

noncomputable section

private lemma bern_eq (n : ℕ) : bernoulliQ n = bernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [bernoulliQ]
    | succ m =>
      rw [bernoulliQ, Fin.sum_univ_eq_sum_range (fun k => ((m + 2).choose k : ℚ) * bernoulliQ k)]
      have hsum : (∑ k ∈ range (m + 1), ((m + 2).choose k : ℚ) * bernoulliQ k) =
          ∑ k ∈ range (m + 1), ((m + 2).choose k : ℚ) * bernoulli k := by
        exact sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)]
      rw [hsum]
      have h := sum_bernoulli (m + 2)
      simp only [show m + 2 ≠ 1 by omega, if_false] at h
      rw [sum_range_succ, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one] at h
      push_cast at h ⊢
      apply (div_eq_iff (by positivity)).2
      linarith

private def b (n : ℕ) : ℚ := bernoulliQ n / (n.factorial : ℚ)

private lemma b1 : b 1 = -1 / 2 := by norm_num [b, bern_eq, bernoulli_one]
private lemma b2 : b 2 = 1 / 12 := by norm_num [b, bern_eq, bernoulli_two, Nat.factorial]
private lemma bern_odd (k : ℕ) : bernoulliQ (2 * k + 3) = 0 := by
  rw [bern_eq]
  exact bernoulli_eq_zero_of_odd ⟨k + 1, by omega⟩ (by omega)

private lemma bern_four : bernoulliQ 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  norm_num [sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    show bernoulli 3 = 0 from (bern_eq 3).symm.trans (bern_odd 0)] at h
  rw [bern_eq]
  norm_num [Nat.choose] at h
  linarith

private lemma choose_rat (n k : ℕ) (h : k ≤ n) :
    (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) =
      (n.factorial : ℚ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private abbrev P := MvPolynomial (Fin 2) ℚ
private def a : P := MvPolynomial.X 0
private def c : P := MvPolynomial.X 1
private abbrev C : ℚ →+* P := MvPolynomial.C

private def B (p : P) : PowerSeries P :=
  PowerSeries.mk fun n => C (b n) * p ^ n

private def E (p : P) : PowerSeries P :=
  PowerSeries.mk fun n => C (1 / ((n+1).factorial : ℚ)) * p ^ n

set_option maxHeartbeats 1500000 in
private lemma BE (p : P) : B p * E p = 1 := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (B p) * PowerSeries.coeff j (E p))]
  simp only [B, E, PowerSeries.coeff_mk]
  have ht : ∀ k ∈ range (n+1),
      (C (b k) * p ^ k) * (C (1 / ((n-k+1).factorial : ℚ)) * p ^ (n-k)) =
        C ((1 / ((n+1).factorial : ℚ)) * ((n+1).choose k * bernoulli k)) * p ^ n := by
    intro k hk
    have hkn : k ≤ n := by simpa using mem_range.mp hk
    have hc := choose_rat (n+1) k (by omega)
    rw [show n+1-k = n-k+1 by omega] at hc
    have hq : b k * (1 / ((n-k+1).factorial : ℚ)) =
        (1 / ((n+1).factorial : ℚ)) * ((n+1).choose k * bernoulli k) := by
      rw [b, bern_eq, ← hc]
      field_simp [show ((n+1).choose k : ℚ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : k ≤ n+1)))]
    calc
      _ = C (b k * (1 / ((n-k+1).factorial : ℚ))) * (p ^ k * p ^ (n-k)) := by
        rw [map_mul]; ring
      _ = _ := by rw [hq, ← pow_add, Nat.add_sub_cancel' hkn]
  rw [sum_congr rfl ht, ← sum_mul, ← map_sum, ← mul_sum, sum_bernoulli]
  cases n with
  | zero => simp [PowerSeries.coeff_one]
  | succ n => simp [PowerSeries.coeff_one]

private def F (p : P) : PowerSeries P := PowerSeries.rescale p (PowerSeries.exp P) - 1

private lemma F_eq (p : P) : F p = PowerSeries.C p * (PowerSeries.X * E p) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [F, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [PowerSeries.coeff_one]
  | succ n =>
    simp [F, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, E, MvPolynomial.algebraMap_eq, pow_succ]
    ring

private lemma E_add (p q : P) :
    PowerSeries.C (p+q) * E (p+q) =
      PowerSeries.C (p*q) * PowerSeries.X * (E p * E q) +
        PowerSeries.C p * E p + PowerSeries.C q * E q := by
  have h : F (p+q) = F p * F q + F p + F q := by
    unfold F
    rw [← PowerSeries.exp_mul_exp_eq_exp_add p q]
    ring
  rw [F_eq, F_eq, F_eq] at h
  rw [map_mul]
  apply PowerSeries.mul_X_injective
  linear_combination h

private lemma B_add (p q : P) :
    PowerSeries.C (p+q) * (B p * B q) =
      PowerSeries.C (p*q) * PowerSeries.X * B (p+q) +
        PowerSeries.C p * (B q * B (p+q)) +
        PowerSeries.C q * (B p * B (p+q)) := by
  linear_combination B p * B q * B (p+q) * E_add p q -
    PowerSeries.C (p+q) * B p * B q * BE (p+q) +
    PowerSeries.C p * B q * B (p+q) * BE p +
    PowerSeries.C q * B p * B (p+q) * BE q +
    PowerSeries.C (p*q) * PowerSeries.X * B (p+q) *
      (B q * E q * BE p + BE q)
private def G (n : ℕ) (p q : P) : P :=
  ∑ j ∈ range (n+1), (p+q) ^ j * q ^ (n-j)

private lemma geom (n : ℕ) (p q : P) :
    p * G n p q = (p+q) ^ (n+1) - q ^ (n+1) := by
  simpa [G, mul_comm, mul_left_comm, mul_assoc] using geom_sum₂_mul (p+q) q (n+1)

private lemma coeff_diff (p q : P) (m : ℕ) :
    PowerSeries.coeff (m+1) (B p * B (p+q) - B p * B q) =
      p * ∑ k ∈ range (m+1), C (b k * b (m-k+1)) * (p ^ k * G (m-k) p q) := by
  have hc (z : P) :
      PowerSeries.coeff (m+1) (B p * B z) =
        ∑ k ∈ range (m+2), (C (b k) * p ^ k) * (C (b (m+1-k)) * z ^ (m+1-k)) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (B p) * PowerSeries.coeff j (B z))]
    simp only [B, PowerSeries.coeff_mk]
  rw [map_sub, hc, hc, ← sum_sub_distrib, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, sub_self, add_zero, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [show m+1-k = m-k+1 by have := mem_range.mp hk; omega, map_mul, ← mul_sub, ← mul_sub, ← geom]
  ring

private def S (m k : ℕ) : P :=
  C (b k * b (m-k+1)) * (a ^ k * G (m-k) a c + c ^ k * G (m-k) c a)

private lemma a_ne : a ≠ 0 := MvPolynomial.X_ne_zero _
private lemma c_ne : c ≠ 0 := MvPolynomial.X_ne_zero _

private lemma S_sum (m : ℕ) :
    (∑ k ∈ range (m+1), S m k) + C (b m) * (a+c) ^ m = 0 := by
  have h : PowerSeries.coeff (m+1) (PowerSeries.C (a+c) * (B a * B c)) = _ :=
    congrArg (PowerSeries.coeff (m+1)) (B_add a c)
  rw [PowerSeries.coeff_C_mul] at h
  simp only [map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_succ_X_mul] at h
  have hd : c * PowerSeries.coeff (m+1) (B a * B (a+c) - B a * B c) +
      a * PowerSeries.coeff (m+1) (B c * B (c+a) - B c * B a) +
      (a*c) * PowerSeries.coeff m (B (a+c)) = 0 := by
    rw [add_comm c a, mul_comm (B c) (B a)]
    simp only [map_sub]
    linear_combination -h
  rw [coeff_diff, coeff_diff] at hd
  simp only [B, PowerSeries.coeff_mk] at hd
  have hs : (∑ k ∈ range (m+1), S m k) =
      (∑ k ∈ range (m+1), C (b k * b (m-k+1)) * (a ^ k * G (m-k) a c)) +
      ∑ k ∈ range (m+1), C (b k * b (m-k+1)) * (c ^ k * G (m-k) c a) := by
    simp only [S, mul_add, sum_add_distrib]
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero a_ne c_ne)
  rw [hs]
  linear_combination hd

private lemma S_one (m : ℕ) (hm : 2 ≤ m) :
    S m 1 = C (b m * (-1 / 2)) * (2 * (a+c)^m - a^m - c^m) := by
  rw [S, show m-1+1 = m by omega, b1, pow_one, pow_one, geom, geom, add_comm c a,
    mul_comm (-1 / 2 : ℚ), show m-1+1 = m by omega]
  ring

private lemma S_self (m : ℕ) :
    S m m = C (b m * (-1 / 2)) * (a^m + c^m) := by
  simp [S, G, b1]

private lemma S_rest (m : ℕ) (hm : 2 ≤ m) : ∑ k ∈ (range m).erase 1, S m k = 0 := by
  have h := S_sum m
  rw [sum_range_succ, ← add_sum_erase _ _ (mem_range.mpr (show 1 < m by omega)),
    S_one m hm, S_self] at h
  rw [map_mul] at h
  have hh : 2 * C (-1 / 2) = (-1 : P) := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  linear_combination h - C (b m) * (a+c)^m * hh

section Lie

variable {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
  (h : isRealLieAlg br)

include h

private lemma add_left (v w z : L) : br (v+w) z = br v z + br w z := h.1 _ _ _
private lemma add_right (v w z : L) : br v (w+z) = br v w + br v z := h.2.1 _ _ _
private lemma smul_left (r : ℝ) (v w : L) : br (r • v) w = r • br v w := h.2.2.1 _ _ _
private lemma smul_right (r : ℝ) (v w : L) : br v (r • w) = r • br v w := h.2.2.2.1 _ _ _
private lemma neg_left (v w : L) : br (-v) w = -br v w := by
  simpa using smul_left h (-1) v w
private lemma neg_right (v w : L) : br v (-w) = -br v w := by
  simpa using smul_right h (-1) v w
private lemma sub_left (v w z : L) : br (v-w) z = br v z - br w z := by
  simp only [sub_eq_add_neg, add_left h, neg_left h]
private lemma sub_right (v w z : L) : br v (w-z) = br v w - br v z := by
  simp only [sub_eq_add_neg, add_right h, neg_right h]
private lemma skew (v w : L) : br v w = -br w v := by
  have hh := h.2.2.2.2.1 (v+w)
  simp only [add_left h, add_right h, h.2.2.2.2.1, zero_add, add_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

private lemma deriv (y v w : L) : br y (br v w) = br (br y v) w + br v (br y w) := by
  have hh := h.2.2.2.2.2 y v w
  rw [skew h w y, neg_right h, skew h w (br y v)] at hh
  rw [← add_zero (br (br y v) w + br v (br y w)), ← hh]
  abel

private lemma list_zero (ls : List L) : adList br ls 0 = 0 := by
  have hz (y : L) : br y 0 = 0 := by simpa using smul_right h 0 y y
  induction ls with
  | nil => rfl
  | cons y ys ih => simp only [adList, ih, hz]

omit h [AddCommGroup L] [Module ℝ L] in
private lemma list_const (n : ℕ) (y z : L) :
    adList br (List.ofFn (fun _ : Fin n => y)) z = adPow br y n z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ, adList, adPow, ih]

private lemma pow_add' (y : L) (n : ℕ) (v w : L) :
    adPow br y n (v+w) = adPow br y n v + adPow br y n w := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [adPow, ih, add_right h]

private lemma pow_smul' (y : L) (n : ℕ) (r : ℝ) (v : L) :
    adPow br y n (r • v) = r • adPow br y n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [adPow, ih, smul_right h]

private lemma pow_neg' (y : L) (n : ℕ) (v : L) :
    adPow br y n (-v) = -adPow br y n v := by
  simpa using pow_smul' h y n (-1) v

private lemma pow_sub' (y : L) (n : ℕ) (v w : L) :
    adPow br y n (v-w) = adPow br y n v - adPow br y n w := by
  simp only [sub_eq_add_neg, pow_add' h, pow_neg' h]

omit h [AddCommGroup L] [Module ℝ L] in
private lemma pow_step (y : L) (n : ℕ) (v : L) :
    adPow br y (n+1) v = adPow br y n (br y v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change br y (adPow br y (n+1) v) = br y (adPow br y n (br y v))
    rw [ih]

omit h

private def J (y z u : L) (n : ℕ) : L :=
  ∑ j ∈ range (n+1), adPow br y j (br z (adPow br y (n-j) u))

include h in
private lemma J_smul (y z u : L) (n : ℕ) (t : ℝ) :
    J (br := br) y (t • z) u n = t • J (br := br) y z u n := by
  simp only [J, smul_left h, pow_smul' h, smul_sum]

include h in
private lemma J_tel (y z u : L) (n : ℕ) :
    J (br := br) y (br y z) u n =
      adPow br y (n+1) (br z u) - br z (adPow br y (n+1) u) := by
  let f (j : ℕ) := adPow br y j (br z (adPow br y (n+1-j) u))
  have ht : ∀ j ∈ range (n+1),
      adPow br y j (br (br y z) (adPow br y (n-j) u)) = f (j+1) - f j := by
    intro j hj
    have hjn := mem_range.mp hj
    dsimp [f]
    rw [show n+1-(j+1) = n-j by omega, pow_step,
      show n+1-j = n-j+1 by omega]
    change _ = adPow br y j (br y (br z (adPow br y (n-j) u))) -
      adPow br y j (br z (br y (adPow br y (n-j) u)))
    rw [deriv h y z (adPow br y (n-j) u), pow_add' h]
    abel
  rw [J, sum_congr rfl ht, sum_range_sub]
  simp [f, adPow]

private def U (x : L × L) := x.2 - x.1
private def A (x : L × L) := (1 / 2 : ℝ) • (x.1+x.2)

include h in
private lemma ell_bin (x : L × L) (y : L) : ell2_01 br x y = br (A x) y := by
  rw [ell2_01, A, smul_left h]

include h in
private lemma U_bin (x w : L × L) :
    U (ell2_00 br x w) = br (A x) (U w) - br (A w) (U x) := by
  rw [skew h (A w) (U x)]
  simp only [U, A, ell2_00, smul_left h, smul_right h, add_left h, add_right h,
    sub_left h, sub_right h]
  module

include h in
private lemma A_bin (x w : L × L) :
    A (ell2_00 br x w) = br (A x) (A w) + (1/4 : ℝ) • br (U x) (U w) := by
  simp only [U, A, ell2_00, smul_left h, smul_right h, add_left h, add_right h,
    sub_left h, sub_right h]
  module

private lemma insert_succ (x : L × L) (z y : L) (r : ℕ) :
    ellInsert br x z y (r+1) = ((b (r+2) * ((r+1).factorial : ℚ) : ℚ) : ℝ) •
      J (br := br) y z (U x) (r+1) := by
  change _ = _ • ∑ j ∈ range (r+2), _
  rw [ellInsert]
  simp only [bernCoeff, if_neg (show r+2 ≠ 1 by omega), b, U]

private lemma diag_eq (x : L × L) (y : L) (k : ℕ) (hk : k ≠ 1) :
    ellDiag br x y k = (bernoulliQ k : ℝ) • adPow br y k (U x) := by
  rcases k with _ | _ | k
  · simp [ellDiag, ell1, bern_eq, adPow, U]
  · exact (hk rfl).elim
  · rfl

private def eval (br : L → L → L) (y u v : L) : P →+ L :=
  (Finsupp.liftAddHom fun (d : Fin 2 →₀ ℕ) =>
    { toFun := fun (q : ℚ) => (q : ℝ) • br (adPow br y (d 0) u) (adPow br y (d 1) v)
      map_zero' := by simp
      map_add' := by intros; simp only [Rat.cast_add, add_smul] }).comp
    (AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

private lemma eval_monom (y u v : L) (d : Fin 2 →₀ ℕ) (q : ℚ) :
    eval br y u v (MvPolynomial.monomial d q) =
      (q : ℝ) • br (adPow br y (d 0) u) (adPow br y (d 1) v) := by
  unfold eval
  change (Finsupp.liftAddHom _) (Finsupp.single d q) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

private lemma eval_C (y u v : L) (q : ℚ) (p : P) :
    eval br y u v (C q * p) = (q : ℝ) • eval br y u v p := by
  induction p using MvPolynomial.induction_on' with
  | add p w hp hw => rw [mul_add, map_add, hp, hw, map_add, smul_add]
  | monomial d z => rw [MvPolynomial.C_mul_monomial, eval_monom, eval_monom, Rat.cast_mul, smul_smul]

include h in
private lemma eval_step (y u v : L) (p : P) :
    eval br y u v ((a+c)*p) = br y (eval br y u v p) := by
  induction p using MvPolynomial.induction_on' with
  | add p w hp hw => rw [mul_add, map_add, hp, hw, map_add, add_right h]
  | monomial d z =>
    change eval br y u v ((MvPolynomial.monomial (Finsupp.single 0 1) 1 +
      MvPolynomial.monomial (Finsupp.single 1 1) 1) * MvPolynomial.monomial d z) = _
    simp only [add_mul, map_add, MvPolynomial.monomial_mul,
      eval_monom, one_mul, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      zero_add, Nat.add_comm 1]
    rw [adPow, adPow, smul_right h, deriv h y (adPow br y (d 0) u) (adPow br y (d 1) v), smul_add]

include h in
private lemma eval_pow (y u v : L) (j : ℕ) (p : P) :
    eval br y u v ((a+c)^j*p) = adPow br y j (eval br y u v p) := by
  induction j with
  | zero => simp [adPow]
  | succ j ih => rw [pow_succ', mul_assoc, eval_step h, ih, adPow]

private lemma eval_mixed (y u v : L) (i j : ℕ) :
    eval br y u v (a^i*c^j) = br (adPow br y i u) (adPow br y j v) := by
  simp only [a, c, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    eval_monom, one_mul, Rat.cast_one, one_smul, Finsupp.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add, add_zero]

include h in
private lemma eval_G (y u v : L) (k n : ℕ) :
    eval br y u v (a^k * G n a c + c^k * G n c a) =
      J (br := br) y (adPow br y k u) v n - J (br := br) y (adPow br y k v) u n := by
  simp only [G, J, map_add, mul_sum, map_sum, ← sum_neg_distrib, sub_eq_add_neg]
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [show a^k * ((a+c)^j * c^(n-j)) = (a+c)^j * (a^k*c^(n-j)) by ring,
      eval_pow h, eval_mixed]
  · apply sum_congr rfl
    intro j _
    rw [show c^k * ((c+a)^j * a^(n-j)) = (a+c)^j * (a^(n-j)*c^k) by ring,
      eval_pow h, eval_mixed, skew h (adPow br y (n-j) u) (adPow br y k v), pow_neg' h]

private def T (br : L → L → L) (m : ℕ) (x w : L × L) (y : L) (k : ℕ) : L :=
  (m.choose k : ℝ) • (ellInsert br w (ellDiag br x y k) y (m-k) -
    ellInsert br x (ellDiag br w y k) y (m-k))

private lemma insert_pos (x : L × L) (z y : L) (n : ℕ) (hn : 0 < n) :
    ellInsert br x z y n =
      ((b (n+1) * (n.factorial : ℚ) : ℚ) : ℝ) • J (br := br) y z (U x) n := by
  cases n with
  | zero => omega
  | succ r => exact insert_succ x z y r

include h in
private lemma T_rest (m k : ℕ) (hk : k < m) (hk1 : k ≠ 1) (x w : L × L) (y : L) :
    T br m x w y k = (m.factorial : ℝ) • eval br y (U x) (U w) (S m k) := by
  rw [T, insert_pos _ _ _ _ (by omega), insert_pos _ _ _ _ (by omega),
    diag_eq _ _ _ hk1, diag_eq _ _ _ hk1, S, eval_C, eval_G h]
  simp only [J_smul h, ← smul_sub, smul_smul]
  have hc := choose_rat m k (by omega)
  have he : (m.choose k : ℚ) * ((b (m-k+1) * ((m-k).factorial : ℚ)) * bernoulliQ k) =
      (m.factorial : ℚ) * (b k * b (m-k+1)) := by
    rw [show b k = bernoulliQ k / (k.factorial : ℚ) from rfl, ← hc]
    field_simp
  have heR := congrArg (fun q : ℚ => (q : ℝ)) he
  simp only [Rat.cast_mul, Rat.cast_natCast] at heR ⊢
  rw [heR]

include h in
private lemma T_one (m : ℕ) (hm : 2 ≤ m) (x w : L × L) (y : L) :
    T br m x w y 1 = (bernoulliQ m : ℝ) •
      ((adPow br y m (br (A w) (U x)) - br (A w) (adPow br y m (U x))) -
       (adPow br y m (br (A x) (U w)) - br (A x) (adPow br y m (U w)))) := by
  rw [T, Nat.choose_one_right, insert_pos _ _ _ _ (by omega), insert_pos _ _ _ _ (by omega),
    ellDiag, ellDiag, ell_bin h, ell_bin h, skew h (A x) y, skew h (A w) y]
  have hn : m-1+1 = m := by omega
  have js (v u : L) : J (br := br) y (-br y v) u (m-1) =
      -(adPow br y m (br v u) - br v (adPow br y m u)) := by
    rw [← neg_one_smul ℝ (br y v), J_smul h, J_tel h, hn, neg_one_smul]
  rw [js, js, hn, ← smul_sub, smul_smul, neg_sub_neg]
  have he : (m : ℚ) * (b m * ((m-1).factorial : ℚ)) = bernoulliQ m := by
    have hf : (m.factorial : ℚ) = (m : ℚ) * ((m-1).factorial : ℚ) := by
      have hf' : m.factorial = m * (m-1).factorial := calc
        m.factorial = (m-1+1).factorial := congrArg Nat.factorial hn.symm
        _ = (m-1+1) * (m-1).factorial := Nat.factorial_succ _
        _ = m * (m-1).factorial := by rw [hn]
      exact_mod_cast hf'
    rw [b, hf]
    field_simp
  have heR := congrArg (fun q : ℚ => (q : ℝ)) he
  simp only [Rat.cast_mul, Rat.cast_natCast] at heR ⊢
  rw [heR]

include h in
private lemma stasheff (m : ℕ) (x w : L × L) (y : L) :
    ellDiag br (ell2_00 br x w) y m + (∑ k ∈ range (m+1), T br m x w y k) = 0 := by
  rcases m with _ | _ | n
  · simp only [T, Nat.zero_add, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, one_smul,
      Nat.sub_self, ellDiag, ell1, ellInsert]
    change U (ell2_00 br x w) + (ell2_01 br w (U x) - ell2_01 br x (U w)) = 0
    rw [U_bin h, ell_bin h, ell_bin h]
    abel
  · rw [sum_range_succ, range_one, sum_singleton]
    simp only [T, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul,
      Nat.sub_zero, Nat.sub_self, ellDiag, ell1, ellInsert]
    change ell2_01 br (ell2_00 br x w) y +
      (ellInsert br w (U x) y 1 - ellInsert br x (U w) y 1 +
        (ell2_01 br w (ell2_01 br x y) - ell2_01 br x (ell2_01 br w y))) = 0
    simp only [ell_bin h, A_bin h, add_left h, smul_left h, insert_succ]
    norm_num
    norm_num [b2]
    have hj (z u : L) : J (br := br) y z u 1 = br z (br y u) + br y (br z u) := by
      simp only [J, sum_range_succ, range_one, sum_singleton, Nat.sub_zero, Nat.sub_self, adPow]
    rw [hj, hj, skew h (U w) (U x), neg_right h, skew h (U w) (br y (U x)),
      skew h (br (U x) (U w)) y, deriv h y (U x) (U w),
      skew h (br (A x) (A w)) y, deriv h y (A x) (A w),
      skew h (A x) y, skew h (A w) y, neg_right h, neg_right h,
      skew h (A w) (br y (A x))]
    module
  · let m := n+2
    have hm : 2 ≤ m := by omega
    change ellDiag br (ell2_00 br x w) y m + (∑ k ∈ range (m+1), T br m x w y k) = 0
    rw [sum_range_succ, ← add_sum_erase _ _ (mem_range.mpr (show 1 < m by omega)), T_one h m hm]
    have hr : ∑ k ∈ (range m).erase 1, T br m x w y k = 0 := by
      calc
        _ = (m.factorial : ℝ) • eval br y (U x) (U w) (∑ k ∈ (range m).erase 1, S m k) := by
          rw [map_sum, smul_sum]
          apply sum_congr rfl
          intro k hk
          exact T_rest h m k (mem_range.mp (mem_erase.mp hk).2) (mem_erase.mp hk).1 x w y
        _ = 0 := by rw [S_rest m hm, map_zero, smul_zero]
    rw [hr, add_zero, diag_eq _ _ _ (by omega : m ≠ 1), U_bin h, pow_sub' h]
    have ht : T br m x w y m = (bernoulliQ m : ℝ) •
        (br (A w) (adPow br y m (U x)) - br (A x) (adPow br y m (U w))) := by
      simp only [T, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self, ellInsert, ell_bin h,
        diag_eq _ _ _ (by omega : m ≠ 1), smul_right h, smul_sub]
    rw [ht]
    simp only [smul_sub]
    abel

end Lie

private lemma main_proof : type_of% @OMA.S_mo_325814.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp [bern_eq], ?_, ?_, bern_odd 0, bern_four, bern_odd⟩
    · norm_num [bern_eq, bernoulli_one]
    · norm_num [bern_eq, bernoulli_two]
  · intro L _ _ br h
    refine ⟨fun x w => ⟨rfl, rfl⟩, fun x => sub_self x, fun x w => rfl, ?_, ?_⟩
    · intro n x ys
      simp only [ellHigher, sub_self, list_zero h, sum_const_zero, smul_zero]
    · intro k x ys
      have hb : bernCoeff (2*k+3) = 0 := by
        simp [bernCoeff, bern_odd]
      simp only [ellHigher, hb, Rat.cast_zero, zero_smul]
  · intro L _ _ br h
    refine ⟨?_, ?_, ?_, fun m x w y => stasheff h m x w y⟩
    · intro n x ys τ
      simp only [ellHigher]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl)
    · intro n x y hn
      rcases n with _ | _ | n
      · omega
      · omega
      simp only [ellHigher, ellDiag, list_const, sum_const, card_univ, Fintype.card_perm,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, bernCoeff,
        if_neg (by omega : n+2 ≠ 1), Rat.cast_div, Rat.cast_natCast]
      rw [div_mul_cancel₀ _ (by positivity)]
    · intro x y z
      apply Prod.ext
      · exact h.2.2.2.2.2 x.1 y.1 z.1
      · exact h.2.2.2.2.2 x.2 y.2 z.2

end
end OMA.S_mo_325814.Proof

theorem OMA.solution : type_of% @OMA.S_mo_325814.main :=
  OMA.S_mo_325814.Proof.main_proof
