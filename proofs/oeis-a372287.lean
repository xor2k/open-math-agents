import OMAStatements.S_oeis_a372287
import Mathlib

namespace A372287H
open OMA.S_oeis_a372287

theorem oddPart_odd : ∀ x, 0 < x → oddPart x % 2 = 1 ∧ 0 < oddPart x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rw [oddPart]
    split_ifs with h
    · exact ih (x/2) (by omega) (by omega)
    · omega

theorem oddPart_even (x : ℕ) (hx : 0 < x) (he : x % 2 = 0) : oddPart x = oddPart (x/2) := by
  rw [oddPart, dif_pos ⟨hx, he⟩]

theorem oddPart_odd' (x : ℕ) (he : x % 2 = 1) : oddPart x = x := by
  rw [oddPart, dif_neg (by omega)]

theorem reduced_odd (x : ℕ) : reduced x % 2 = 1 ∧ 0 < reduced x := oddPart_odd _ (by omega)

theorem reach_odd : ∀ x, 0 < x → ∃ t, (collatzStep^[t]) x = oddPart x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases he : x % 2 = 0
    · obtain ⟨t, ht⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨t+1, ?_⟩
      rw [Function.iterate_succ_apply, oddPart_even x hx he]
      simpa [collatzStep, he] using ht
    · exact ⟨0, by simp [oddPart_odd' x (by omega)]⟩

theorem reach_reduced (m : ℕ) (hm : m % 2 = 1) : ∃ t, (collatzStep^[t]) m = reduced m := by
  obtain ⟨t, ht⟩ := reach_odd (3*m+1) (by omega)
  refine ⟨t+1, ?_⟩
  rw [Function.iterate_succ_apply]
  simpa [collatzStep, show m % 2 ≠ 0 by omega, reduced] using ht

theorem reach_iter : ∀ n m, m % 2 = 1 → ∃ t, (collatzStep^[t]) m = (reduced^[n]) m := by
  intro n
  induction n with
  | zero => intro m _; exact ⟨0, rfl⟩
  | succ n ih =>
    intro m hm
    obtain ⟨t, ht⟩ := reach_reduced m hm
    obtain ⟨s, hs⟩ := ih (reduced m) (reduced_odd m).1
    refine ⟨s + t, ?_⟩
    rw [Function.iterate_add_apply, ht, hs, Function.iterate_succ_apply]

theorem fwd : ∀ t x, 0 < x → (collatzStep^[t]) x = 1 → ∃ n, (reduced^[n]) (oddPart x) = 1 := by
  intro t
  induction t with
  | zero => intro x _ h; simp at h; subst h; exact ⟨0, by simp [oddPart_odd']⟩
  | succ t ih =>
    intro x hx h
    rw [Function.iterate_succ_apply] at h
    by_cases he : x % 2 = 0
    · rw [oddPart_even x hx he]
      exact ih (x/2) (by omega) (by simpa [collatzStep, he] using h)
    · obtain ⟨n, hn⟩ := ih (3*x+1) (by omega) (by simpa [collatzStep, he] using h)
      refine ⟨n+1, ?_⟩
      rw [oddPart_odd' x (by omega), Function.iterate_succ_apply]
      exact hn

theorem red1 : reduced 1 = 1 := by simp [reduced, oddPart_even, oddPart_odd']
theorem red3 : reduced 3 = 5 := by simp [reduced, oddPart_even, oddPart_odd']
theorem red5 : reduced 5 = 1 := by simp [reduced, oddPart_even, oddPart_odd']

theorem entry_eq (n k : ℕ) (hn : 0 < n) : entry n k = ((reduced^[n]) (2*k-1) + 5) / 6 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  simp [entry, Function.iterate_succ_apply']

end A372287H

open OMA.S_oeis_a372287 A372287H in
theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := by
  constructor
  · intro hc k hk
    obtain ⟨t, ht⟩ := hc (2*k-1) (by omega)
    obtain ⟨n, hn⟩ := fwd t (2*k-1) (by omega) ht
    rw [oddPart_odd' _ (by omega)] at hn
    refine ⟨n+1, by omega, ?_⟩
    rw [entry_eq _ _ (by omega), Function.iterate_succ_apply', hn, red1]
  · intro hc x hx
    obtain ⟨t, ht⟩ := reach_odd x hx
    obtain ⟨ho, hp⟩ := oddPart_odd x hx
    obtain ⟨n, hn, he⟩ := hc ((oddPart x + 1)/2) (by omega)
    rw [entry_eq _ _ hn] at he
    have hk : 2 * ((oddPart x + 1)/2) - 1 = oddPart x := by omega
    rw [hk] at he
    obtain ⟨n', rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    have hy := reduced_odd ((reduced^[n']) (oddPart x))
    rw [Function.iterate_succ_apply'] at he
    obtain ⟨s, hs⟩ := reach_iter (n'+1+2) (oddPart x) ho
    refine ⟨s + t, ?_⟩
    rw [Function.iterate_add_apply, ht, hs]
    rw [show (reduced^[n'+1+2]) (oddPart x) = reduced (reduced (reduced ((reduced^[n']) (oddPart x)))) by
      simp only [Function.iterate_succ_apply']]
    generalize reduced ((reduced^[n']) (oddPart x)) = z at he hy ⊢
    have : z = 1 ∨ z = 3 ∨ z = 5 := by omega
    rcases this with rfl | rfl | rfl <;> simp [red1, red3, red5]
