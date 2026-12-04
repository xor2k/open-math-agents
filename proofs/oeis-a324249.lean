import OMAStatements.S_oeis_a324249
open OMA.S_oeis_a324249

namespace OMA.A324249Proof

lemma strip_eq_of_le (k l n : ℕ) (hk : n ≤ k) (hl : n ≤ l) :
    strip k n = strip l n := by
  induction k generalizing l n with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    cases l <;> simp [strip]
  | succ k ih =>
    cases l with
    | zero =>
      have hn : n = 0 := by omega
      subst n
      simp [strip]
    | succ l =>
      simp only [strip]
      split
      · rename_i h
        have hn : 0 < n := h.1
        exact ih l (n / 2) (by omega) (by omega)
      · rfl

lemma oddPart_even (n : ℕ) (h : n % 2 = 0) :
    oddPart n = oddPart (n / 2) := by
  cases n with
  | zero => rfl
  | succ n =>
    have hp : 0 < n + 1 := by omega
    simp only [oddPart, strip, if_pos (And.intro hp h)]
    exact strip_eq_of_le n ((n + 1) / 2) ((n + 1) / 2) (by omega) (by omega)

lemma oddPart_odd (n : ℕ) (h : n % 2 ≠ 0) :
    oddPart n = n := by
  cases n with
  | zero => rfl
  | succ n => simp [oddPart, strip, h]

lemma strip_spec (k n : ℕ) (hn : 0 < n) (hk : n ≤ k) :
    0 < strip k n ∧ strip k n % 2 ≠ 0 ∧
      ∃ j : ℕ, collatz^[j] n = strip k n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [strip]
    split
    · rename_i h
      have he := h.2
      obtain ⟨hp, ho, j, hj⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨hp, ho, j + 1, ?_⟩
      rw [Function.iterate_succ_apply, collatz, if_pos he, hj]
    · rename_i h
      exact ⟨hn, fun he => h ⟨hn, he⟩, 0, rfl⟩

lemma oddPart_iter (k n : ℕ) :
    ∃ j : ℕ, step^[j] (oddPart n) = oddPart (collatz^[k] n) := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨j, hj⟩ := ih (collatz n)
    by_cases h : n % 2 = 0
    · have he : oddPart (collatz n) = oddPart n := by
        rw [collatz, if_pos h, oddPart_even n h]
      exact ⟨j, he ▸ hj⟩
    · have he : oddPart (collatz n) = step (oddPart n) := by
        rw [collatz, if_neg h, oddPart_odd n h, step]
      exact ⟨j + 1, (Function.iterate_succ_apply step j (oddPart n)).trans (he ▸ hj)⟩

lemma step_iter_reachable (k n : ℕ) (hn : 0 < n) (ho : n % 2 ≠ 0) :
    0 < step^[k] n ∧ ∃ j : ℕ, collatz^[j] n = step^[k] n := by
  induction k generalizing n with
  | zero => exact ⟨hn, 0, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hs : 0 < 3 * n + 1 := by omega
    obtain ⟨hp, hodd, j, hj⟩ := strip_spec (3 * n + 1) (3 * n + 1) hs le_rfl
    change 0 < step n at hp
    change step n % 2 ≠ 0 at hodd
    change collatz^[j] (3 * n + 1) = step n at hj
    have hreach : collatz^[j + 1] n = step n := by
      rw [Function.iterate_succ_apply, collatz, if_neg ho, hj]
    obtain ⟨hq, l, hl⟩ := ih (step n) hp hodd
    exact ⟨hq, l + (j + 1), by rw [Function.iterate_add_apply, hreach, hl]⟩

end OMA.A324249Proof

open OMA.A324249Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a324249.main := by
  constructor
  · constructor
    · intro hc n hn ho hstay
      have hnodd : n % 2 ≠ 0 := by
        obtain ⟨a, ha⟩ := ho
        omega
      obtain ⟨k, hk⟩ := hc n (by omega)
      obtain ⟨j, hj⟩ := oddPart_iter k n
      rw [hk, oddPart_odd n hnodd] at hj
      change step^[j] n = 1 at hj
      have hex : ∃ t : ℕ, step^[t] n < n := ⟨j, by omega⟩
      let m := Nat.find hex
      have hm : step^[m] n < n := Nat.find_spec hex
      have hfirst (i : ℕ) (hi : i < m) : n ≤ step^[i] n := by
        exact Nat.le_of_not_gt (Nat.find_min hex hi)
      have hm5 : 5 < m := by
        by_contra! h
        exact (Nat.not_lt_of_ge (hstay ⟨m, by omega⟩)) hm
      refine ⟨m, ⟨hm5, hm, fun i => hfirst i i.isLt⟩, ?_⟩
      intro t ht
      rcases lt_trichotomy t m with h | h | h
      · exact ((Nat.not_lt_of_ge (hfirst t h)) ht.2.1).elim
      · exact h
      · exact ((Nat.not_lt_of_ge (ht.2.2 ⟨m, h⟩)) hm).elim
    · intro hr n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        by_cases h1 : n = 1
        · exact ⟨0, h1⟩
        have hn1 : 1 < n := by omega
        by_cases he : n % 2 = 0
        · obtain ⟨j, hj⟩ := ih (n / 2) (by omega) (by omega)
          exact ⟨j + 1, by rw [Function.iterate_succ_apply, collatz, if_pos he, hj]⟩
        · have ho : Odd n := ⟨n / 2, by omega⟩
          have hd : ∃ k : ℕ, step^[k] n < n := by
            by_cases hstay : ∀ i : Fin 6, n ≤ step^[(i : ℕ)] n
            · obtain ⟨k, hk, _⟩ := hr n hn1 ho hstay
              exact ⟨k, hk.2.1⟩
            · push Not at hstay
              obtain ⟨i, hi⟩ := hstay
              exact ⟨i, hi⟩
          obtain ⟨k, hk⟩ := hd
          obtain ⟨hp, j, hj⟩ := step_iter_reachable k n hn he
          obtain ⟨l, hl⟩ := ih (step^[k] n) hk hp
          exact ⟨l + j, by rw [Function.iterate_add_apply, hj, hl]⟩
  · refine ⟨?_, ?_, ?_⟩
    · decide
    · unfold DropsAt
      decide
    · unfold DropsAt
      decide
