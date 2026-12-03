import OMAStatements.S_oeis_a245709
import Mathlib

namespace OMA.S_oeis_a245709_aux
open OMA.S_oeis_a245709

lemma next_odd (p : ℕ) (hp : 2 ≤ p) : Odd (next p) := by
  have hne : {q | p < q ∧ Nat.Prime q}.Nonempty := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq2⟩
  have h := Nat.sInf_mem hne
  have hp2 : Nat.Prime (next p) := h.2
  have hgt : p < next p := h.1
  rcases hp2.eq_two_or_odd' with h2 | h2
  · omega
  · exact h2

lemma shift_odd (n : ℕ) : Odd (shift n) := by
  unfold shift
  rw [Nat.odd_iff, List.prod_nat_mod]
  have : ∀ x ∈ n.primeFactorsList.map next, x % 2 = 1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact Nat.odd_iff.1 (next_odd p (Nat.prime_of_mem_primeFactorsList hp).two_le)
  have h2 : (n.primeFactorsList.map next).map (· % 2) = List.replicate (n.primeFactorsList.map next).length 1 := by
    apply List.eq_replicate_iff.2
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact this y hy
  rw [h2, List.prod_replicate]
  simp

lemma perm_odd (m : ℕ) (hm : m % 2 = 1) : Odd (perm m) := by
  rw [perm]
  by_cases h : m ≤ 1
  · rw [dif_pos h]
    have : m = 1 := by omega
    subst this; exact odd_one
  · rw [dif_neg h, if_neg (by omega)]
    exact shift_odd _

end OMA.S_oeis_a245709_aux

theorem OMA.solution : type_of% @OMA.S_oeis_a245709.main := by
  rintro n ⟨hn, ⟨e, he0, hpe, hen⟩, -⟩
  have hodd : e % 2 = 0 := by
    by_contra h
    have := OMA.S_oeis_a245709_aux.perm_odd e (by omega)
    rw [hpe] at this
    exact (Nat.not_odd_iff_even.2 (even_two_mul _)) this
  have he : e = 2 * n := by omega
  subst he
  unfold OMA.S_oeis_a245709.evenHalf
  rw [hpe]
  omega
