import OMAReductions.R_oeis_a154404_R1
import Mathlib

section

open OMA.S_oeis_a154404

/-- The Fibonacci indices 2 through 5 and Catalan indices 1 through 5 suffice
for all integers from 5 through 200. For each pair, the prime is the remainder. -/
private theorem bounded_representations :
    ∀ i : Fin 196, ∃ s : Fin 4, ∃ t : Fin 5,
      let f := Nat.fib (s.val + 2)
      let c := catalan (t.val + 1)
      let p := i.val + 5 - (f + c)
      p.Prime ∧ p % 2 = 1 ∧ p + f + c = i.val + 5 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  intro n hn hgt
  let i : Fin 196 := ⟨n - 5, by omega⟩
  have hi : i.val + 5 = n := by
    dsimp [i]
    omega
  obtain ⟨s, t, hp⟩ := bounded_representations i
  dsimp only at hp
  rw [hi] at hp
  let p := n - (Nat.fib (s.val + 2) + catalan (t.val + 1))
  obtain ⟨hprime, hodd, hsum⟩ := hp
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(p, s.val + 2, t.val + 1), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · have hs := s.isLt
    have ht := t.isLt
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    change p < n + 1 ∧ (2 ≤ s.val + 2 ∧ s.val + 2 ≤ n + 1) ∧
      (1 ≤ t.val + 1 ∧ t.val + 1 ≤ n)
    have hp_le : p ≤ n := Nat.sub_le n _
    omega
  · exact ⟨hprime, Nat.odd_iff.mpr hodd, hsum⟩

end
