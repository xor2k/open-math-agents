import OMAStatements.S_mo_392985
open OMA.S_mo_392985

theorem OMA.solution : type_of% @OMA.S_mo_392985.main := by
  intro q n B hq hB
  have remainder_descent {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) :
      b % d < a % d ↔ d ≤ a % d + (b - a) % d := by
    have hadd : b % d = (a % d + (b - a) % d) % d := by
      conv_lhs => rw [← Nat.add_sub_of_le hab]
      exact Nat.add_mod a (b - a) d
    have ha := Nat.mod_lt a hd
    have hsub := Nat.mod_lt (b - a) hd
    by_cases hc : d ≤ a % d + (b - a) % d
    · have hsmall : a % d + (b - a) % d - d < d := by omega
      rw [hadd, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt hsmall]
      omega
    · rw [hadd, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hc)]
      omega
  have : Fact q.Prime := ⟨hq⟩
  have hp : StrictMono primeAt :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold totalDescents totalValuations
  apply Finset.sum_congr rfl
  intro i hi
  have hle : primeAt i - 1 ≤ primeAt (i + 1) - 1 :=
    Nat.sub_le_sub_right (hp (Nat.lt_succ_self i)).le 1
  rw [padicValNat_choose hle (hB i (Finset.mem_range.mp hi)), Finset.sum_boole]
  apply congrArg Finset.card
  ext m
  simp only [Finset.mem_filter, remainder_descent hle (pow_pos hq.pos m)]
