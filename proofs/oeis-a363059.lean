import OMAStatements.S_oeis_a363059
open OMA.S_oeis_a363059

private def a363059_a : Fin 3 → ℕ := ![2, 4, 256]

private def a363059_b : Fin 3 → ℕ := ![1, 3, 129]

private lemma a363059_avoid {p n : ℕ}
    (h : ¬ p ∣ (2 * n + 1) * (4 * n + 3) * (256 * n + 129)) :
    ∀ i : Fin 3, ¬ p ∣ a363059_a i * n + a363059_b i := by
  intro i hi
  apply h
  fin_cases i
  · change p ∣ 2 * n + 1 at hi
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hi _) _
  · change p ∣ 4 * n + 3 at hi
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _
  · change p ∣ 256 * n + 129 at hi
    exact dvd_mul_of_dvd_right hi _

private lemma a363059_admissible (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, ∀ i : Fin 3, ¬ p ∣ a363059_a i * n + a363059_b i := by
  have hc : Nat.gcd (1 * 3 * 129) (5 * 11 * 641) = 1 := by decide
  by_cases h : p ∣ 1 * 3 * 129
  · refine ⟨2, a363059_avoid ?_⟩
    change ¬ p ∣ 5 * 11 * 641
    intro h'
    have hg := Nat.dvd_gcd h h'
    rw [hc] at hg
    exact hp.not_dvd_one hg
  · exact ⟨0, a363059_avoid h⟩

private lemma a363059_card_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp e, Finset.card_map, Finset.card_range]

private lemma a363059_coprime_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : p.Coprime q := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact hne ((hq.dvd_iff_eq hp.ne_one).mp h).symm

private lemma a363059_good {r : ℕ} (hr : r.Prime) (hr₂ : r ≠ 2)
    (hp : (2 * r + 1).Prime) (hq : (128 * r + 1).Prime) :
    Good (2 * (2 * r + 1) * (128 * r + 1)) := by
  let p := 2 * r + 1
  let q := 128 * r + 1
  change p.Prime at hp
  change q.Prime at hq
  have hrpos := hr.pos
  have h₂p : 2 < p := by
    dsimp [p]
    omega
  have h₂q : 2 < q := by
    dsimp [q]
    omega
  have hpq : p < q := by
    dsimp [p, q]
    omega
  have cp : (2 : ℕ).Coprime p := a363059_coprime_primes Nat.prime_two hp h₂p.ne
  have cq : (2 * p).Coprime q :=
    (a363059_coprime_primes Nat.prime_two hq h₂q.ne).mul_left
      (a363059_coprime_primes hp hq hpq.ne)
  have cr : (2 : ℕ).Coprime r := a363059_coprime_primes Nat.prime_two hr hr₂.symm
  have hsq : ((2 * p * q) ^ 2).divisors.card = 27 := by
    rw [mul_pow, (cq.pow 2 2).card_divisors_mul, mul_pow, (cp.pow 2 2).card_divisors_mul,
      a363059_card_prime_pow Nat.prime_two, a363059_card_prime_pow hp,
      a363059_card_prime_pow hq]
  have htot : (2 * p * q).totient = 2 ^ 8 * r ^ 2 := by
    have hpm : p - 1 = 2 * r := by simp [p]
    have hqm : q - 1 = 128 * r := by simp [q]
    rw [Nat.totient_mul cq, Nat.totient_mul cp, Nat.totient_prime Nat.prime_two,
      Nat.totient_prime hp, Nat.totient_prime hq, hpm, hqm]
    change 1 * (2 * r) * (128 * r) = 2 ^ 8 * r ^ 2
    ring
  change 0 < 2 * p * q ∧ ((2 * p * q) ^ 2).divisors.card = (2 * p * q).totient.divisors.card
  refine ⟨by positivity, hsq.trans ?_⟩
  rw [htot, (cr.pow 8 2).card_divisors_mul,
    a363059_card_prime_pow Nat.prime_two, a363059_card_prime_pow hr]

theorem OMA.solution : type_of% @OMA.S_oeis_a363059.main := by
  intro hd
  have hcoeff : ∀ i, 0 < a363059_a i ∧ Nat.gcd (a363059_a i) (a363059_b i) = 1 := by
    intro i
    fin_cases i <;> decide
  have hs := hd a363059_a a363059_b hcoeff a363059_admissible
  let f : ℕ → ℕ := fun n => 2 * (2 * (2 * n + 1) + 1) * (128 * (2 * n + 1) + 1)
  have hf : StrictMono f := by
    intro x y hxy
    dsimp [f]
    have hp : 2 * (2 * x + 1) + 1 < 2 * (2 * y + 1) + 1 := by omega
    have hq : 128 * (2 * x + 1) + 1 ≤ 128 * (2 * y + 1) + 1 := by omega
    calc
      2 * (2 * (2 * x + 1) + 1) * (128 * (2 * x + 1) + 1)
          < 2 * (2 * (2 * y + 1) + 1) * (128 * (2 * x + 1) + 1) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp (by decide)) (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  apply (hs.image hf.injective.injOn).mono
  rintro k ⟨n, hn, rfl⟩
  change ∀ i : Fin 3, (a363059_a i * n + a363059_b i).Prime at hn
  have hr := hn 0
  have hp := hn 1
  have hq := hn 2
  change (2 * n + 1).Prime at hr
  change (4 * n + 3).Prime at hp
  change (256 * n + 129).Prime at hq
  change Good (f n)
  apply a363059_good hr (by omega)
  · rwa [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega]
  · rwa [show 128 * (2 * n + 1) + 1 = 256 * n + 129 by omega]
