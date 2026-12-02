import OMAStatements.S_mo_58408

theorem OMA.solution : type_of% @OMA.S_mo_58408.main := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
      intro h
      have hq : q % 2 = 1 := Nat.odd_iff.mp (h q (Multiset.mem_cons_self q s)).2
      have hs : s.sum % 2 = s.card % 2 :=
        ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.add_comm s.card 1]
      calc
        (q + s.sum) % 2 = (q % 2 + s.sum % 2) % 2 := Nat.add_mod q s.sum 2
        _ = (1 % 2 + s.card % 2) % 2 := by rw [hq, hs]
        _ = (1 + s.card) % 2 := (Nat.add_mod 1 s.card 2).symm
