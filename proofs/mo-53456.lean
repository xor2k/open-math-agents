import OMAStatements.S_mo_53456

private theorem valuation_add_digitSum (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial + (p.digits n).sum = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    let q := n / p
    have hq : q < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.out.one_lt
    have hval : padicValNat p n.factorial = padicValNat p q.factorial + q :=
      (padicValNat_mul_div_factorial n).symm.trans (padicValNat_factorial_mul q)
    rw [hval, Nat.digits_eq_cons_digits_div hp.out.one_lt hn, List.sum_cons, Nat.mul_add]
    change (p - 1) * padicValNat p q.factorial + (p - 1) * q +
      (n % p + (p.digits q).sum) = n
    calc
      _ = ((p - 1) * padicValNat p q.factorial + (p.digits q).sum) +
          (p - 1) * q + n % p := by ac_rfl
      _ = p * q + n % p := by
        rw [ih q hq, Nat.add_comm q ((p - 1) * q), ← Nat.succ_mul]
        rw [show (p - 1).succ = p from Nat.sub_add_cancel hp.out.pos]
      _ = n := Nat.div_add_mod n p

theorem OMA.solution : type_of% @OMA.S_mo_53456.main := by
  intro p n hp
  exact Nat.eq_sub_of_add_eq (valuation_add_digitSum p n (hp := ⟨hp⟩))
