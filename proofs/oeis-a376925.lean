import OMAStatements.S_oeis_a376925
import Mathlib

namespace OMA.S_oeis_a376925.Sol

open OMA.S_oeis_a376925

lemma pow_of_not (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0)
    (h : ∀ d : ℕ, d.Prime → d ∣ n → d = p) : ∃ k, n = p ^ k :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn (fun {d} hd hdn => h d hd hdn)⟩

lemma pow2 (n : ℕ) (hs : IsSmooth 3 n) (h3 : ¬ 3 ∣ n) : ∃ k, n = 2 ^ k := by
  refine pow_of_not 2 n Nat.prime_two hs.1.ne' ?_
  intro d hd hdn
  have := hs.2 d hd hdn
  have h2 := hd.two_le
  interval_cases d
  · rfl
  · exact absurd hdn h3

lemma pow3 (n : ℕ) (hs : IsSmooth 3 n) (h3 : ¬ 2 ∣ n) : ∃ k, n = 3 ^ k := by
  refine pow_of_not 3 n Nat.prime_three hs.1.ne' ?_
  intro d hd hdn
  have := hs.2 d hd hdn
  have h2 := hd.two_le
  interval_cases d
  · exact absurd hdn h3
  · rfl

lemma eq_one (n : ℕ) (hs : IsSmooth 3 n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) : n = 1 := by
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hd := Nat.minFac_dvd n
  have := hs.2 _ hp hd
  have h2' := hp.two_le
  interval_cases h : n.minFac
  · exact h2 (h ▸ hd)
  · exact h3 (h ▸ hd)

lemma has23 (n : ℕ) (hs : IsSmooth 3 n) (h : 2 ≤ n) : 2 ∣ n ∨ 3 ∣ n := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hd := Nat.minFac_dvd n
  have := hs.2 _ hp hd
  have h2' := hp.two_le
  interval_cases h : n.minFac
  · exact Or.inl (h ▸ hd)
  · exact Or.inr (h ▸ hd)

lemma a1 (a b : ℕ) (h : 2 ^ a + 1 = 3 ^ b) : a ≤ 3 := by
  by_contra ha
  push_neg at ha
  have h8 : 8 ∣ 2 ^ a := by
    have : 2 ^ 3 ∣ 2 ^ a := pow_dvd_pow 2 ha.le
    simpa using this
  have hb : 3 ^ b % 8 = 1 := by omega
  have hbe : Even b := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨c, rfl⟩ := hodd
    have : 3 ^ (2 * c + 1) % 8 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    rw [this] at hb; exact absurd hb (by norm_num)
  obtain ⟨c, rfl⟩ := hbe
  have hc : 2 ^ a = (3 ^ c - 1) * (3 ^ c + 1) := by
    have h1 : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
    have : 3 ^ (c + c) = 3 ^ c * 3 ^ c := pow_add _ _ _
    zify [h1] at *
    nlinarith
  have d1 : (3 ^ c - 1) ∣ 2 ^ a := ⟨_, hc⟩
  have d2 : (3 ^ c + 1) ∣ 2 ^ a := ⟨3 ^ c - 1, by rw [hc]; ring⟩
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d1
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d2
  have h1 : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
  have hij : 2 ^ j = 2 ^ i + 2 := by omega
  have hc2 : 2 ≤ c := by
    by_contra hc2
    push_neg at hc2
    have h16 : 16 ≤ 2 ^ a := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    interval_cases c <;> norm_num at h <;> omega
  have h9 : 9 ≤ 3 ^ c := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ c := pow_le_pow_right₀ (by norm_num) hc2
  have hi2 : 2 ≤ i := by
    by_contra hh
    push_neg at hh
    interval_cases i <;> simp at hi' <;> omega
  have hj2 : 2 ≤ j := by
    by_contra hh
    push_neg at hh
    interval_cases j <;> simp at hj' <;> omega
  have h4i : 4 ∣ 2 ^ i := by
    have : 2 ^ 2 ∣ 2 ^ i := pow_dvd_pow 2 hi2
    simpa using this
  have h4j : 4 ∣ 2 ^ j := by
    have : 2 ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 hj2
    simpa using this
  omega

lemma a2 (a b : ℕ) (h : 3 ^ b + 1 = 2 ^ a) : b ≤ 1 := by
  by_contra hb
  push_neg at hb
  have h9 : 9 ∣ 3 ^ b := by
    have : 3 ^ 2 ∣ 3 ^ b := pow_dvd_pow 3 hb
    simpa using this
  have e9 : 2 ^ a % 9 = 1 := by omega
  have key : ∀ a : ℕ, 2 ^ a % 9 = 1 → 2 ^ a % 7 = 1 := by
    intro a ha
    have hs : 2 ^ a = 64 ^ (a / 6) * 2 ^ (a % 6) := by
      rw [show (64:ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]
      congr 1; omega
    have m9 : 2 ^ a % 9 = 2 ^ (a % 6) % 9 := by
      rw [hs, Nat.mul_mod, Nat.pow_mod]; norm_num
    have m7 : 2 ^ a % 7 = 2 ^ (a % 6) % 7 := by
      rw [hs, Nat.mul_mod, Nat.pow_mod]; norm_num
    have : a % 6 < 6 := Nat.mod_lt _ (by norm_num)
    rw [m9] at ha
    rw [m7]
    interval_cases (a % 6) <;> simp_all
  have e7 := key a e9
  have h7 : 7 ∣ 3 ^ b := by omega
  have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) h7
  omega

lemma consec (y : ℕ) (hy : 2 ≤ y) (h1 : IsSmooth 3 y) (h2 : IsSmooth 3 (y + 1)) : y ≤ 8 := by
  by_cases e : 2 ∣ y
  · have e3 : ¬ 2 ∣ (y + 1) := by omega
    obtain ⟨k, hk⟩ := pow3 _ h2 e3
    have k1 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have n3 : ¬ 3 ∣ y := by
      intro h3
      have : 3 ∣ y + 1 := by rw [hk]; exact dvd_pow_self 3 k1
      omega
    obtain ⟨j, hj⟩ := pow2 _ h1 n3
    have := a1 j k (by omega)
    have hj3 : j ≤ 3 := this
    calc y = 2 ^ j := hj
      _ ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj3
  · obtain ⟨k, hk⟩ := pow3 _ h1 e
    have k1 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have n3 : ¬ 3 ∣ (y + 1) := by
      intro h3
      have : 3 ∣ y := by rw [hk]; exact dvd_pow_self 3 k1
      omega
    obtain ⟨j, hj⟩ := pow2 _ h2 n3
    have := a2 j k (by omega)
    have : y ≤ 3 := by
      calc y = 3 ^ k := hk
        _ ≤ 3 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
    omega

lemma keyl (x y : ℕ) (hx : IsSmooth 3 x) (hy : IsSmooth 3 y) (hc : Nat.Coprime x y)
    (hs : IsSmooth 3 (x + y)) : x + y ≤ 9 := by
  have hx0 := hx.1
  have hy0 := hy.1
  by_cases hx1 : x = 1
  · subst hx1
    by_cases hy1 : y = 1
    · omega
    · have := consec y (by omega) hy (by rw [add_comm]; exact hs)
      omega
  · by_cases hy1 : y = 1
    · subst hy1
      have := consec x (by omega) hx hs
      omega
    · exfalso
      have hx2 : 2 ≤ x := by omega
      have hy2 : 2 ≤ y := by omega
      have c2 : ¬ (2 ∣ x ∧ 2 ∣ y) := fun ⟨h1, h2⟩ => by
        have := Nat.dvd_gcd h1 h2
        rw [hc.gcd_eq_one] at this; omega
      have c3 : ¬ (3 ∣ x ∧ 3 ∣ y) := fun ⟨h1, h2⟩ => by
        have := Nat.dvd_gcd h1 h2
        rw [hc.gcd_eq_one] at this; omega
      have dx := has23 x hx hx2
      have dy := has23 y hy hy2
      have := eq_one (x + y) hs (by omega) (by omega)
      omega

end OMA.S_oeis_a376925.Sol

namespace OMA.S_oeis_a376925
open Sol

theorem sol : IsGreatest (Sums 2) 9 := by
  have p3 : Nat.nth Nat.Prime (2 - 1) = 3 := Nat.nth_prime_one_eq_three
  constructor
  · refine ⟨8, 1, by norm_num, ?_, ?_, ?_, by norm_num⟩ <;> rw [p3] <;> refine ⟨by norm_num, fun q hq hd => ?_⟩
    · have : q ∣ 2 ^ 3 := by simpa using hd
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow this)
      omega
    · have := hq.one_lt; have := Nat.le_of_dvd (by norm_num) hd; omega
    · have : q ∣ 3 ^ 2 := by simpa using hd
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow this)
      omega
  · rintro s ⟨x, y, hc, hx, hy, hs, rfl⟩
    rw [p3] at hx hy hs
    exact keyl x y hx hy hc hs

end OMA.S_oeis_a376925

theorem OMA.solution : type_of% @OMA.S_oeis_a376925.main := OMA.S_oeis_a376925.sol
