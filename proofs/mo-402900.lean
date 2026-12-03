import OMAStatements.S_mo_402900
import Mathlib

private lemma mod_ne_zero_of_prime {m s p : ℕ} (hlt : p < m + s)
    (hp_ms : Nat.Prime (m + s)) (hp : Nat.Prime p) : (m + s) % p ≠ 0 := by
  intro h
  have hdvd : p ∣ m + s := Nat.dvd_of_mod_eq_zero h
  rcases hp_ms.eq_one_or_self_of_dvd p hdvd with rfl | heq
  · exact hp.ne_one rfl
  · omega

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm hprimes
  have h1 : Nat.Prime (m + 1) := hprimes 1 (by decide)
  have h31 : Nat.Prime (m + 31) := hprimes 31 (by decide)
  have h33 : Nat.Prime (m + 33) := hprimes 33 (by decide)
  have h39 : Nat.Prime (m + 39) := hprimes 39 (by decide)
  have h63 : Nat.Prime (m + 63) := hprimes 63 (by decide)
  have h219 : Nat.Prime (m + 219) := hprimes 219 (by decide)
  have h235 : Nat.Prime (m + 235) := hprimes 235 (by decide)
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have h2_1 := mod_ne_zero_of_prime (p := 2) (by omega) h1 hp2
  have h3_1 := mod_ne_zero_of_prime (p := 3) (by omega) h1 hp3
  have h3_33 := mod_ne_zero_of_prime (p := 3) (by omega) h33 hp3
  have h5_1 := mod_ne_zero_of_prime (p := 5) (by omega) h1 hp5
  have h5_33 := mod_ne_zero_of_prime (p := 5) (by omega) h33 hp5
  have h5_39 := mod_ne_zero_of_prime (p := 5) (by omega) h39 hp5
  have h5_235 := mod_ne_zero_of_prime (p := 5) (by omega) h235 hp5
  have h7_1 := mod_ne_zero_of_prime (p := 7) (by omega) h1 hp7
  have h7_31 := mod_ne_zero_of_prime (p := 7) (by omega) h31 hp7
  have h7_33 := mod_ne_zero_of_prime (p := 7) (by omega) h33 hp7
  have h7_39 := mod_ne_zero_of_prime (p := 7) (by omega) h39 hp7
  have h7_63 := mod_ne_zero_of_prime (p := 7) (by omega) h63 hp7
  have h7_219 := mod_ne_zero_of_prime (p := 7) (by omega) h219 hp7
  omega
