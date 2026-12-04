import OMAStatements.S_oeis_a105413
import Mathlib

open OMA.S_oeis_a105413

lemma a105413_prime_gap {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (ha_gt : 2 < a) (hab : a < b) : a + 2 ≤ b := by
  have ha_odd : a % 2 = 1 :=
    ha.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hb_odd : b % 2 = 1 :=
    hb.mod_two_eq_one_iff_ne_two.mpr (by omega)
  omega

lemma a105413_no_prime_triple {p : ℕ} (hp_gt : 3 < p)
    (hp : p.Prime) (hp₂ : (p + 2).Prime) (hp₄ : (p + 4).Prime) : False := by
  have nonzero {n : ℕ} (hn : n.Prime) (hn_gt : 3 < n) : n % 3 ≠ 0 := by
    intro hz
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hz) (by decide) hn_gt hn
  have hrem : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by
    have hlt := Nat.mod_lt p (by decide : 0 < 3)
    omega
  rcases hrem with h | h | h
  · exact nonzero hp hp_gt h
  · apply nonzero hp₂ (by omega)
    rw [Nat.add_mod p 2 3, h] <;> decide
  · apply nonzero hp₄ (by omega)
    rw [Nat.add_mod p 4 3, h] <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105413.main) := by
  intro hall
  have hgood : (goodIndices 2).Infinite := hall 2 (by decide)
  obtain ⟨i, hi, hi_gt⟩ := hgood.exists_gt 3
  have hprimes : (Set.ofPred Nat.Prime).Infinite := by
    first
    | exact Nat.infinite_setOfPred_prime
    | exact Nat.infinite_setOf_prime
  let p := Nat.nth Nat.Prime
  have hprime (j : ℕ) : (p j).Prime := Nat.nth_mem_of_infinite hprimes j
  have hmono : StrictMono p := Nat.nth_strictMono hprimes
  have hindex : i ≤ p i := Nat.le_nth (fun hf => (hprimes hf).elim)
  have hlarge : 3 < p i := by omega
  change (p i + 2).Prime ∧ (p (i + 2) - 2).Prime at hi
  obtain ⟨hleft, hright⟩ := hi
  have hinc₁ : p i < p (i + 1) := hmono (by omega)
  have hinc₂ : p (i + 1) < p (i + 2) := hmono (by omega)
  have hgap₁ : p i + 2 ≤ p (i + 1) :=
    a105413_prime_gap (hprime i) (hprime (i + 1)) (by omega) hinc₁
  have hbound₁ : p (i + 1) ≤ p i + 2 := by
    by_contra hn
    have hlt : p i + 2 < p (i + 1) := by omega
    have hle : p i + 2 ≤ p i :=
      Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (k := i) hlt hleft
    omega
  have hgap₂ : p (i + 1) + 2 ≤ p (i + 2) :=
    a105413_prime_gap (hprime (i + 1)) (hprime (i + 2)) (by omega) hinc₂
  have hlt : p (i + 2) - 2 < p (i + 2) := by omega
  have hbound₂ : p (i + 2) - 2 ≤ p (i + 1) :=
    Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (k := i + 1) hlt hright
  have hfour : p (i + 2) = p i + 4 := by omega
  apply a105413_no_prime_triple hlarge (hprime i) hleft
  rw [← hfour]
  exact hprime (i + 2)
