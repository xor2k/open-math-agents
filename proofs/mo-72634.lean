import OMAStatements.S_mo_72634

open OMA.S_mo_72634

lemma OMA.mo72634_two_prime_factors (p q k : ℕ) {m : ℕ}
    (hm : m = p * (q * k)) (hp : p.Prime) (hq : q.Prime)
    (hp₂ : 2 < p) (hq₂ : 2 < q) : ¬ IsFactorable 2 m := by
  intro hf
  unfold IsFactorable at hf
  obtain ⟨P, n, hmul, hs, hP⟩ := hf
  unfold IsSmooth at hs
  have hpn : ¬ p ∣ n := fun hd => (not_le_of_gt hp₂) (hs.2 p hp hd)
  have hprod : p ∣ P * n := ⟨q * k, hmul.symm.trans hm⟩
  have hpP : p ∣ P := (hp.dvd_mul.mp hprod).resolve_right hpn
  have hEq : P = p := by
    rcases hP with hOne | ⟨hPrime, _⟩
    · rw [hOne] at hpP
      have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hpP
      omega
    · exact ((Nat.prime_dvd_prime_iff_eq hp hPrime).mp hpP).symm
  have hmul' : p * n = p * (q * k) := by
    simpa only [hEq] using hmul.symm.trans hm
  have hn : n = q * k := by
    first
    | exact Nat.eq_of_mul_eq_mul_left hp.pos hmul'
    | simpa only [mul_right_inj' hp.ne_zero] using hmul'
  exact (not_le_of_gt hq₂) (hs.2 q hq ⟨k, hn⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72634.main) := by
  have hbad : ∀ m : ℕ, 2313 ≤ m → m ≤ 2325 → ¬ IsFactorable 2 m := by
    intro m hlo hhi
    interval_cases m
    · apply OMA.mo72634_two_prime_factors 3 3 257 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 13 89 2 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 5 463 1 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 3 193 4 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 7 331 1 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 19 61 2 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 3 773 1 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 5 29 16 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 11 211 1 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 3 3 258 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 23 101 1 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 7 83 4 <;> norm_num
    · apply OMA.mo72634_two_prime_factors 3 5 155 <;> norm_num
  have hpow : 2325 ≤ (2 : ℕ) ^ 12 := by norm_num
  have hlog : Nat.clog 2 2325 ≤ 12 := Nat.clog_le_of_le_pow hpow
  intro h
  obtain ⟨m, hlo, hhi, hf⟩ := h 2325 (by norm_num)
  exact hbad m (by omega) hhi hf
