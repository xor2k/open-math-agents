import OMAReductions.R_Erdos396_erdos_396_R44
import Mathlib

/-!
# Prime valuations of central binomial coefficients and falling factorials
-/

private theorem centralBinom_factorization_add (p n : ℕ) :
    n.centralBinom.factorization p + n.factorial.factorization p + n.factorial.factorization p =
      (2 * n).factorial.factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [← Nat.centralBinom_eq_two_mul_choose, show 2 * n - n = n by omega] at h
  have hn := Nat.factorial_ne_zero n
  simpa only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n) hn) hn,
    Nat.factorization_mul (Nat.centralBinom_ne_zero n) hn, Finsupp.coe_add, Pi.add_apply]
    using congrArg (fun x : ℕ => x.factorization p) h

private theorem centralBinom_factorization_div (n : ℕ) {p : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p = (n / p ^ n.factorization p).centralBinom.factorization p := by
  have step (m : ℕ) : (p * m).centralBinom.factorization p = m.centralBinom.factorization p := by
    have h₁ := centralBinom_factorization_add p (p * m)
    have h₂ := centralBinom_factorization_add p m
    rw [show 2 * (p * m) = p * (2 * m) by ac_rfl] at h₁
    simp only [Nat.factorization_factorial_mul hp] at h₁
    omega
  have shift (a m : ℕ) :
      (p ^ a * m).centralBinom.factorization p = m.centralBinom.factorization p := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ', mul_assoc, step, ih]
  calc
    _ = (p ^ n.factorization p * (n / p ^ n.factorization p)).centralBinom.factorization p :=
      congrArg (fun x : ℕ => x.centralBinom.factorization p)
        (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    _ = _ := shift _ _

/-- Compare two successive powers of `p`, as in LB3's proof of
`Erdos396.erdos_396.R33.H1`, to match the valuations of complementary summands. -/
private theorem factorization_sub_of_lt_pow {p i n : ℕ} (hp : p.Prime) (hin : i < n)
    (hi : 0 < i) (hip : i < p ^ n.factorization p) :
    (n - i).factorization p = i.factorization p := by
  have hv : i.factorization p < n.factorization p := by
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hip) (Nat.le_of_dvd hi ((hp.pow_dvd_iff_le_factorization hi.ne').mpr h))
  have hdiv {j : ℕ} (hj : j ≤ n.factorization p) : p ^ j ∣ n :=
    (hp.pow_dvd_iff_le_factorization (Nat.zero_lt_of_lt hin).ne').mpr hj
  have hlo := Nat.dvd_sub (hdiv hv.le) (Nat.ordProj_dvd i p)
  have hhi : ¬ p ^ (i.factorization p + 1) ∣ n - i := by
    intro hd
    apply Nat.pow_succ_factorization_not_dvd hi.ne' hp
    simpa only [Nat.sub_sub_self hin.le] using Nat.dvd_sub (hdiv hv) hd
  rw [hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hin).ne'] at hlo hhi
  omega

private theorem descFactorial_factorization {p k n : ℕ} (hp : p.Prime) (hkn : k < n)
    (hk : k < p ^ n.factorization p) :
    (n.descFactorial (k + 1)).factorization p = n.factorization p + k.factorial.factorization p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdesc := (Nat.descFactorial_pos.mpr hkn.le).ne'
    rw [Nat.descFactorial_succ n (k + 1), Nat.factorial_succ k,
      Nat.factorization_mul (Nat.sub_pos_of_lt hkn).ne' hdesc,
      Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [ih (by omega) (by omega), factorization_sub_of_lt_pow hp hkn (Nat.succ_pos k) hk]
    simp only [Nat.succ_eq_add_one, add_left_comm, add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44.H1 := by
  constructor
  · intro p k n hp hkn
    constructor
    · exact centralBinom_factorization_div n hp
    · exact descFactorial_factorization hp hkn
  · intro k n hkn
    constructor
    · intro hd
      refine ⟨?_, hd⟩
      intro p hp hk
      let a := n.factorization p
      let m := n / p ^ a
      have hm : 0 < m := Nat.ordCompl_pos p (Nat.zero_lt_of_lt hkn).ne'
      have hval : a + k.factorial.factorization p ≤ m.centralBinom.factorization p := calc
        _ = (n.descFactorial (k + 1)).factorization p :=
          (descFactorial_factorization hp hkn hk).symm
        _ ≤ n.centralBinom.factorization p :=
          Nat.factorization_le_factorization_of_dvd_right hd
            (Nat.descFactorial_pos.mpr hkn).ne' (Nat.centralBinom_ne_zero n)
        _ = _ := centralBinom_factorization_div n hp
      have hchoose : p ^ m.centralBinom.factorization p ≤ 2 * m := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.pow_factorization_choose_le (by omega)
      change p ^ (2 * a + k.factorial.factorization p) ≤ 2 * n
      calc
        _ = p ^ a * p ^ (a + k.factorial.factorization p) := by
          rw [← pow_add, two_mul, add_assoc]
        _ ≤ p ^ a * (2 * m) := Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_right hp.pos hval).trans hchoose)
        _ = 2 * (p ^ a * m) := by ac_rfl
        _ = 2 * n := congrArg (2 * ·) (Nat.ordProj_mul_ordCompl_eq_self n p)
    · exact And.right
