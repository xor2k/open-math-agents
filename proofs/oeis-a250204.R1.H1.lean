import OMAReductions.R_oeis_a250204_R1
import Mathlib

namespace OMA.R_oeis_a250204_R1

/-- Exponents for the finite range, with `k = 1` for the other admissible inputs. -/
private def exponent : ℕ → ℕ
  | 15 | 28 | 31 | 36 | 43 | 50 | 57 | 60 | 65 | 71 | 82 | 85 | 88 | 92 | 98 | 108 | 116 => 2
  | 48 | 93 | 111 => 3
  | 8 | 22 | 78 | 80 | 113 => 4
  | 20 | 41 | 42 | 86 => 5
  | 106 => 6
  | 53 | 75 => 7
  | 67 => 8
  | 97 => 9
  | _ => 1

/-- If `p - 1 = 2 ^ i * 3 ^ j * q ^ k` with `q` prime, Lucas's test only needs the prime factors
`2`, `3`, and `q`. -/
private theorem prime_of_lucas (p : ℕ) (a : ZMod p) (q i j k : ℕ)
    (hq : q.Prime) (hfac : p - 1 = 2 ^ i * 3 ^ j * q ^ k)
    (ha : a ^ (p - 1) = 1) (h₂ : a ^ ((p - 1) / 2) ≠ 1)
    (h₃ : a ^ ((p - 1) / 3) ≠ 1) (hq' : a ^ ((p - 1) / q) ≠ 1) :
    p.Prime := by
  apply lucas_primality p a ha
  intro r hr hd
  rw [hfac, hr.dvd_mul, hr.dvd_mul] at hd
  rcases hd with (hd | hd) | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd)
    exact h₂
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow hd)
    exact h₃
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd)
    exact hq'

private theorem prime_4945537 : Nat.Prime 4945537 := by
  refine prime_of_lucas _ 10 53 7 6 1 (by decide) (by decide) (by reduce_mod_char) ?_ ?_ ?_
  all_goals (reduce_mod_char; decide)

private theorem prime_14836609 : Nat.Prime 14836609 := by
  refine prime_of_lucas _ 11 53 7 7 1 (by decide) (by decide) (by reduce_mod_char) ?_ ?_ ?_
  all_goals (reduce_mod_char; decide)

private theorem prime_20995201 : Nat.Prime 20995201 := by
  refine prime_of_lucas _ 13 5 7 8 2 (by decide) (by decide) (by reduce_mod_char) ?_ ?_ ?_
  all_goals (reduce_mod_char; decide)

private theorem prime_112534273 : Nat.Prime 112534273 := by
  refine prime_of_lucas _ 13 67 8 8 1 (by decide) (by decide) (by reduce_mod_char) ?_ ?_ ?_
  all_goals (reduce_mod_char; decide)

private theorem prime_977536513 : Nat.Prime 977536513 := by
  refine prime_of_lucas _ 5 97 9 9 1 (by decide) (by decide) (by reduce_mod_char) ?_ ?_ ?_
  all_goals (reduce_mod_char; decide)

end OMA.R_oeis_a250204_R1

open OMA.R_oeis_a250204_R1 in
theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 := by
  intro n hn _ hmod hle
  refine ⟨exponent n, ?_⟩
  interval_cases n <;> try exact (hmod (by decide)).elim
  all_goals
    refine ⟨by decide, ?_⟩
    first
    | exact prime_4945537
    | exact prime_14836609
    | exact prime_20995201
    | exact prime_112534273
    | exact prime_977536513
    | norm_num [exponent]
