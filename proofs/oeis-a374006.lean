import OMAStatements.S_oeis_a374006

theorem OMA.solution : type_of% @OMA.S_oeis_a374006.main := by
  intro n c
  constructor
  · intro i
    change n ≤ Nat.nth Nat.Prime i ↔ ((Finset.range n).filter Nat.Prime).card ≤ i
    rw [← Nat.count_eq_card_filter_range]
    exact (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).symm
  · rw [Finset.prod_range_add]
    symm
    apply Nat.mul_div_cancel_left
    exact Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
