import OMAReductions.R_oeis_a186267_R1
import Mathlib

/-! If `t, t+2, t+6` had a prime factor `p ≤ sqrt (t+6)`, then for a suitable `j ∈ {p, 2p, 3p}`
the number `(t-j+1) + f(t-j+1)` equals `t + c - j` (with `c ∈ {0,2,6}` fixed by the residue of
`t-j+1` modulo 3), which is divisible by `p`, as is `j`. -/

namespace A186267H2
open OMA.S_oeis_a186267

lemma f_val (n : ℕ) : ((n : ℤ) + f n) =
    if n % 3 = 1 then (n : ℤ) - 1 else if n % 3 = 2 then (n : ℤ) + 1 else (n : ℤ) + 5 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [f, h, Nat.add_mod] <;> ring

lemma key (t : ℕ) (ht : 7 ≤ t) (hlen : 3 * Nat.sqrt (t + 6) < t)
    (H : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * Nat.sqrt (t + 6) →
      j.Coprime (((t - j + 1 : ℕ) : ℤ) + f (t - j + 1)).natAbs)
    (p c₀ : ℕ) (hp : p.Prime) (hpp : p * p ≤ t + 6) (hc₀ : c₀ = 0 ∨ c₀ = 2 ∨ c₀ = 6)
    (hd₀ : p ∣ t + c₀) : False := by
  obtain ⟨c, hc, hd, h36⟩ : ∃ c, (c = 0 ∨ c = 2 ∨ c = 6) ∧ p ∣ t + c ∧ (p = 3 → c ≠ 6) := by
    by_cases h : p = 3 ∧ c₀ = 6
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by simp, by omega, by simp⟩
    · exact ⟨c₀, hc₀, hd₀, fun h' h'' => h ⟨h', h''⟩⟩
  have hps : p ≤ Nat.sqrt (t + 6) := Nat.le_sqrt.mpr hpp
  have hp2 := hp.two_le
  have h3p : 3 * p ≤ t := by omega
  have hex : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧
      (t + 1 - p * i) % 3 = (if c = 0 then 1 else if c = 2 then 2 else 0) := by
    by_cases h3 : p % 3 = 0
    · have hp3 : p = 3 := by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by omega)
        omega
      have h6 := h36 hp3
      subst hp3
      rcases hc with rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by norm_num; omega⟩
      · exact ⟨1, by omega, by omega, by norm_num; omega⟩
      · exact absurd rfl h6
    · have hpm : p % 3 = 1 ∨ p % 3 = 2 := by omega
      have htm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hc with rfl | rfl | rfl <;> rcases hpm with hpm | hpm <;> rcases htm with htm | htm | htm <;>
      first
        | exact ⟨1, by omega, by omega, by norm_num; omega⟩
        | exact ⟨2, by omega, by omega, by norm_num; omega⟩
        | exact ⟨3, by omega, by omega, by norm_num; omega⟩
  obtain ⟨i, hi1, hi3, hph⟩ := hex
  have hj1 : 1 ≤ p * i := Nat.mul_pos hp.pos hi1
  have hj2 : p * i ≤ 3 * Nat.sqrt (t + 6) := by nlinarith
  have hcop := H (p * i) hj1 hj2
  have hjle : p * i ≤ t := by omega
  have hn : (t - p * i + 1) % 3 = (if c = 0 then 1 else if c = 2 then 2 else 0) := by
    rw [← hph]; congr 1; omega
  have hm : (((t - p * i + 1 : ℕ) : ℤ) + f (t - p * i + 1)) = ((t + c : ℕ) : ℤ) - ((p * i : ℕ) : ℤ) := by
    rw [f_val, hn]
    rcases hc with rfl | rfl | rfl <;> simp <;> omega
  rw [hm] at hcop
  have h1 : p ∣ p * i := Dvd.intro _ rfl
  have h2 : p ∣ (((t + c : ℕ) : ℤ) - ((p * i : ℕ) : ℤ)).natAbs := by
    rw [← Int.natCast_dvd]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr hd) (Int.natCast_dvd_natCast.mpr h1)
  have := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  omega

lemma prime_of (t c : ℕ) (hc : c = 0 ∨ c = 2 ∨ c = 6) (ht : 7 ≤ t)
    (hno : ∀ p, p.Prime → p * p ≤ t + 6 → p ∣ t + c → False) : (t + c).Prime := by
  by_contra hnp
  have h1 : t + c ≠ 1 := by omega
  have hmp := Nat.minFac_prime h1
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < t + c) hnp
  apply hno _ hmp _ (Nat.minFac_dvd _)
  have : (t + c).minFac * (t + c).minFac ≤ t + c := by nlinarith
  omega

theorem sol : OMA.R_oeis_a186267_R1.H2 := by
  intro t ht hlen H
  have hno : ∀ c, (c = 0 ∨ c = 2 ∨ c = 6) → (t + c).Prime := fun c hc =>
    prime_of t c hc ht (fun p hp hpp hd => key t ht hlen H p c hp hpp hc hd)
  exact ⟨by simpa using hno 0 (by simp), hno 2 (by simp), hno 6 (by simp)⟩

end A186267H2

theorem OMA.solution : OMA.R_oeis_a186267_R1.H2 := A186267H2.sol
