import OMAReductions.R_mo_337954_R1

/-!
# Proof of `mo-337954.R1.H1`

Elementary divisibility descent reducing `Y^2 + 432 * d^3 * (d^3 + 12) = X^3` with `6 * d ∣ X`,
`Squarefree d`, `Odd d`, `¬ 3 ∣ d`, and `12 * d^2 < X` to `3 * d * s^2 + d^3 + 12 = 4 * x^3`
with `d < x`, `d < s`, and `Odd s`.
-/

-- Credit: @GusEllerm

namespace OMA.P_mo_337954_R1_H1

private lemma dvd_of_add_eq {k a b c : ℕ} (hb : k ∣ b) (hc : k ∣ c) (h : a + b = c) : k ∣ a :=
  (Nat.dvd_add_iff_left hb).mpr (h ▸ hc)

private lemma prod_primes_dvd {S : Finset ℕ} {s : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ s) :
    (∏ p ∈ S, p) ∣ s := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT]
    have hp : p.Prime := hprime p (Finset.mem_insert_self p T)
    have hTprime : ∀ q ∈ T, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hTdvd : (∏ q ∈ T, q) ∣ s := ih hTprime (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hTprime q hq)).mpr (fun h => hpT (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p T)) hTdvd

private lemma dvd_of_squarefree_dvd_sq {d s : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0)
    (h : d ∣ s ^ 2) : d ∣ s := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := by
    have hfac := Nat.prod_factorization_pow_eq_self hd0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have h1 : ∀ p ∈ d.primeFactors, d.factorization p = 1 := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hge1 : 1 ≤ d.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      have hle1 : d.factorization p ≤ 1 := by
        by_contra! hgt
        have hp2 : p ^ 2 ∣ d := (hp_prime.pow_dvd_iff_le_factorization hd0).mpr hgt
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (hd p (by simpa [sq] using hp2)))
      omega
    calc ∏ p ∈ d.primeFactors, p
        = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
          Finset.prod_congr rfl fun p hp => by rw [h1 p hp, pow_one]
      _ = d := hfac
  rw [← hprod]
  refine prod_primes_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) ?_
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  exact hp_prime.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hp) h)

end OMA.P_mo_337954_R1_H1

theorem OMA.solution : OMA.R_mo_337954_R1.H1 := by
  intro d X Y hsqf hd1 hdodd hd3 h6d hXgt heq
  obtain ⟨u, rfl⟩ := h6d
  have hd0 : d ≠ 0 := by omega
  have heq0 : Y ^ 2 + 432 * d ^ 3 * (d ^ 3 + 12) = 216 * d ^ 3 * u ^ 3 := by
    linarith [show (6 * d * u) ^ 3 = 216 * d ^ 3 * u ^ 3 by ring]
  have h2Y : 2 ∣ Y := by
    have h2sq : 2 ∣ Y ^ 2 := OMA.P_mo_337954_R1_H1.dvd_of_add_eq
      ⟨216 * d ^ 3 * (d ^ 3 + 12), by ring⟩ ⟨108 * d ^ 3 * u ^ 3, by ring⟩ heq0
    exact Nat.prime_two.dvd_of_dvd_pow h2sq
  obtain ⟨Y1, rfl⟩ := h2Y
  have heq1 : Y1 ^ 2 + 108 * d ^ 3 * (d ^ 3 + 12) = 54 * d ^ 3 * u ^ 3 := by
    linarith [show (2 * Y1) ^ 2 = 4 * Y1 ^ 2 by ring]
  have h2Y1 : 2 ∣ Y1 := by
    have h2sq : 2 ∣ Y1 ^ 2 := OMA.P_mo_337954_R1_H1.dvd_of_add_eq
      ⟨54 * d ^ 3 * (d ^ 3 + 12), by ring⟩ ⟨27 * d ^ 3 * u ^ 3, by ring⟩ heq1
    exact Nat.prime_two.dvd_of_dvd_pow h2sq
  obtain ⟨Y2, rfl⟩ := h2Y1
  have heq2 : 2 * Y2 ^ 2 + 54 * d ^ 3 * (d ^ 3 + 12) = 27 * d ^ 3 * u ^ 3 := by
    linarith [show (2 * Y2) ^ 2 = 4 * Y2 ^ 2 by ring]
  have h2u : 2 ∣ u := by
    have h2prod : 2 ∣ 27 * d ^ 3 * u ^ 3 :=
      ⟨Y2 ^ 2 + 27 * d ^ 3 * (d ^ 3 + 12), by linarith⟩
    have h2u3 : 2 ∣ u ^ 3 := by
      have hodd27 : Odd (27 * d ^ 3) := (by decide : Odd 27).mul (hdodd.pow)
      have hcop : Nat.Coprime 2 (27 * d ^ 3) := by
        refine Nat.prime_two.coprime_iff_not_dvd.mpr ?_
        intro h2
        have hm0 := Nat.dvd_iff_mod_eq_zero.mp h2
        have hm1 := Nat.odd_iff.mp hodd27
        omega
      exact hcop.dvd_of_dvd_mul_left h2prod
    exact Nat.prime_two.dvd_of_dvd_pow h2u3
  obtain ⟨x, rfl⟩ := h2u
  have heq3 : Y2 ^ 2 + 27 * d ^ 3 * (d ^ 3 + 12) = 108 * d ^ 3 * x ^ 3 := by
    linarith [show (2 * x) ^ 3 = 8 * x ^ 3 by ring]
  have h3Y2 : 3 ∣ Y2 := by
    have h3sq : 3 ∣ Y2 ^ 2 := OMA.P_mo_337954_R1_H1.dvd_of_add_eq
      ⟨9 * d ^ 3 * (d ^ 3 + 12), by ring⟩ ⟨36 * d ^ 3 * x ^ 3, by ring⟩ heq3
    exact Nat.prime_three.dvd_of_dvd_pow h3sq
  obtain ⟨Y3, rfl⟩ := h3Y2
  have heq4 : Y3 ^ 2 + 3 * d ^ 3 * (d ^ 3 + 12) = 12 * d ^ 3 * x ^ 3 := by
    linarith [show (3 * Y3) ^ 2 = 9 * Y3 ^ 2 by ring]
  have h3Y3 : 3 ∣ Y3 := by
    have h3sq : 3 ∣ Y3 ^ 2 := OMA.P_mo_337954_R1_H1.dvd_of_add_eq
      ⟨d ^ 3 * (d ^ 3 + 12), by ring⟩ ⟨4 * d ^ 3 * x ^ 3, by ring⟩ heq4
    exact Nat.prime_three.dvd_of_dvd_pow h3sq
  obtain ⟨Y4, rfl⟩ := h3Y3
  have heq5 : 3 * Y4 ^ 2 + d ^ 3 * (d ^ 3 + 12) = 4 * d ^ 3 * x ^ 3 := by
    linarith [show (3 * Y4) ^ 2 = 9 * Y4 ^ 2 by ring]
  have hd_dvd_Y4 : d ∣ Y4 := by
    have h3dvd : d ^ 2 ∣ 3 * Y4 ^ 2 := OMA.P_mo_337954_R1_H1.dvd_of_add_eq
      ⟨d * (d ^ 3 + 12), by ring⟩ ⟨4 * d * x ^ 3, by ring⟩ heq5
    have hcop3 : Nat.Coprime (d ^ 2) 3 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hd3).symm.pow_left 2
    have hdsq : d ^ 2 ∣ Y4 ^ 2 := hcop3.dvd_of_dvd_mul_left h3dvd
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdsq
  obtain ⟨t, rfl⟩ := hd_dvd_Y4
  have heq6 : 3 * t ^ 2 + d * (d ^ 3 + 12) = 4 * d * x ^ 3 := by
    have hpos : 0 < d ^ 2 := by positivity
    have : d ^ 2 * (3 * t ^ 2 + d * (d ^ 3 + 12)) = d ^ 2 * (4 * d * x ^ 3) := by
      linarith [show (d * t) ^ 2 = d ^ 2 * t ^ 2 by ring]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hd_dvd_t : d ∣ t := by
    have h3dvd : d ∣ 3 * t ^ 2 := OMA.P_mo_337954_R1_H1.dvd_of_add_eq
      ⟨d ^ 3 + 12, by ring⟩ ⟨4 * x ^ 3, by ring⟩ heq6
    have hcop3 : Nat.Coprime d 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hd3).symm
    exact OMA.P_mo_337954_R1_H1.dvd_of_squarefree_dvd_sq hsqf hd0 (hcop3.dvd_of_dvd_mul_left h3dvd)
  obtain ⟨s, rfl⟩ := hd_dvd_t
  have hmain : 3 * d * s ^ 2 + d ^ 3 + 12 = 4 * x ^ 3 := by
    have hpos : 0 < d := by omega
    have : d * (3 * d * s ^ 2 + d ^ 3 + 12) = d * (4 * x ^ 3) := by
      linarith [show (d * s) ^ 2 = d ^ 2 * s ^ 2 by ring]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hdx : d < x := by
    have : 12 * d * d < 12 * d * x := by linarith
    nlinarith
  have hds : d < s := by
    have hx1 : d + 1 ≤ x := by omega
    have h4x3 : 4 * (d + 1) ^ 3 ≤ 4 * x ^ 3 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hx1 3)
    have hstrict : 3 * d * d ^ 2 < 3 * d * s ^ 2 := by nlinarith
    have hsqlt : d ^ 2 < s ^ 2 := by nlinarith
    nlinarith
  have hsodd : Odd s := by
    obtain ⟨k, hk⟩ := hdodd
    rw [Nat.odd_iff]
    by_contra hne
    have hs2 : s % 2 = 0 := by omega
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hs2
    have hmod : (3 * d * (2 * q) ^ 2 + (2 * k + 1) ^ 3 + 12) % 2 = (4 * x ^ 3) % 2 := by
      rw [← hk, hmain]
    have hlhs : (3 * d * (2 * q) ^ 2 + (2 * k + 1) ^ 3 + 12) % 2 = 1 := by
      have : 3 * d * (2 * q) ^ 2 + (2 * k + 1) ^ 3 + 12 =
          2 * (6 * d * q ^ 2 + 4 * k ^ 3 + 6 * k ^ 2 + 3 * k + 6) + 1 := by ring
      omega
    have hrhs : (4 * x ^ 3) % 2 = 0 := by omega
    omega
  exact ⟨x, s, hdx, hds, hsodd, hmain⟩
