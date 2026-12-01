import OMAStatements.S_arxiv_2304_11709

open Polynomial
open OMA.S_arxiv_2304_11709 (cartier)

private theorem cast_descFactorial (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((n + (p - 1)).descFactorial (p - 1) : ZMod p) = if p ∣ n then -1 else 0 := by
  have hp : p.Prime := Fact.out
  rw [Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range,
    Nat.cast_prod]
  split_ifs with h
  · calc
      (∏ i ∈ Finset.range (p - 1), ((n + 1 + i : ℕ) : ZMod p)) =
          ((Nat.factorial (p - 1) : ℕ) : ZMod p) := by
        rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Nat.cast_add, (ZMod.natCast_eq_zero_iff n p).2 h, add_comm]
      _ = -1 := ZMod.wilsons_lemma p
  · let r := n % p
    have hr : r < p := Nat.mod_lt n hp.pos
    have hr₀ : r ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    let i := p - 1 - r
    have hi : i ∈ Finset.range (p - 1) := Finset.mem_range.mpr (by dsimp [i]; omega)
    have hsum : r + 1 + i = p := by dsimp [i]; omega
    refine Finset.prod_eq_zero hi ?_
    calc
      ((n + 1 + i : ℕ) : ZMod p) = ((r + 1 + i : ℕ) : ZMod p) := by
        simp only [Nat.cast_add, r, ZMod.natCast_mod]
      _ = 0 := by rw [hsum, ZMod.natCast_self]

private theorem coeff_cartier (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (n : ℕ) :
    (cartier p f).coeff n = f.coeff (n * p + (p - 1)) := by
  have hp : p.Prime := Fact.out
  have h : (n + 1) * p = (n * p + (p - 1)) + 1 := by
    rw [Nat.add_mul, one_mul, Nat.add_assoc, Nat.sub_add_cancel hp.one_lt.le]
  rw [cartier, coeff_divX, coeff_contract hp.ne_zero, h, coeff_X_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p _ f
  have hp : p.Prime := Fact.out
  ext n
  rw [← map_frobenius_expand p, coeff_map, frobenius_def, ZMod.pow_card,
    coeff_expand hp.pos, coeff_neg, coeff_iterate_derivative, nsmul_eq_mul,
    cast_descFactorial]
  by_cases h : p ∣ n
  · rw [if_pos h, if_pos h, coeff_cartier, Nat.div_mul_cancel h, neg_one_mul, neg_neg]
  · rw [if_neg h, if_neg h, zero_mul, neg_zero]
