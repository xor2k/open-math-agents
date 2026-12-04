import OMAStatements.S_oeis_a104772
import Mathlib

open OMA.S_oeis_a104772

namespace OMA.A104772

lemma prime_eq_two_of_mod_eq_zero {p : ℕ} (hp : p.Prime) (h : p % 2 = 0) : p = 2 := by
  have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega

lemma encoding_factors (h : goldbach) {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n ∧ evenEncoding n = p * q := by
  have hen : Even n := ⟨n / 2, by omega⟩
  have hex : ∃ a : ℕ, a ≤ n / 2 ∧ a.Prime ∧ (n - a).Prime := by
    obtain ⟨a, b, ha, hb, hab⟩ := h n hn hen
    by_cases hle : a ≤ b
    · exact ⟨a, by omega, ha, by rwa [show n - a = b by omega]⟩
    · exact ⟨b, by omega, hb, by rwa [show n - b = a by omega]⟩
  obtain ⟨a, hal, ha, hna⟩ := hex
  let f : ℕ → Bool := fun p => decide (p.Prime ∧ (n - p).Prime)
  have hfa : f a = true := decide_eq_true ⟨ha, hna⟩
  have ham : a ∈ List.range (n / 2 + 1) := List.mem_range.mpr (by omega)
  cases hfind : (List.range (n / 2 + 1)).find? f with
  | none =>
    have hf := (List.find?_eq_none.mp hfind) a ham
    simp [hfa] at hf
  | some p =>
    have hpm := List.mem_of_find?_eq_some hfind
    have hfp := List.find?_some hfind
    have hpl := List.mem_range.mp hpm
    have hpp : p.Prime ∧ (n - p).Prime := of_decide_eq_true hfp
    refine ⟨p, n - p, hpp.1, hpp.2, by omega, by omega, ?_⟩
    change (((List.range (n / 2 + 1)).find? f).getD 0) *
      (n - ((List.range (n / 2 + 1)).find? f).getD 0) = p * (n - p)
    rw [hfind]
    rfl

lemma decode_double {k : ℕ} (hk : 4 ≤ k) :
    decode (2 * k) = decode k - 1 := by
  have h3 : 2 * k ≠ 3 := by omega
  have h4 : ¬ 2 * k ≤ 4 := by omega
  have he : 2 * k % 2 = 0 := by omega
  rw [decode, if_neg h3, if_neg h4, if_pos he, show 2 * k / 2 = k by omega]

lemma decode_odd_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hl : 5 ≤ p * q) :
    decode (p * q) = p + q := by
  let d := (p * q).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdd : d ∣ p * q := Nat.minFac_dvd _
  have hmin : d ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hdp : d = p := by
    rcases (hd.dvd_mul.mp hdd) with hpdiv | hqdiv
    · rcases (Nat.dvd_prime hp).mp hpdiv with h | h
      · exact (hd.ne_one h).elim
      · exact h
    · rcases (Nat.dvd_prime hq).mp hqdiv with h | h
      · exact (hd.ne_one h).elim
      · omega
  have hdiv : p * q / p = q := by
    rw [Nat.mul_comm p q, Nat.mul_div_cancel _ hp.pos]
  have hodd : ¬ p * q % 2 = 0 := by
    rw [Nat.mul_mod, hpodd, hqodd]
    decide
  rw [decode, if_neg (show p * q ≠ 3 by omega), if_neg (show ¬ p * q ≤ 4 by omega),
    if_neg hodd]
  dsimp only
  rw [show (p * q).minFac = p from hdp, hdiv, if_pos ⟨hp, hq⟩]

lemma decode_even_encoding (h : goldbach) {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) :
    decode (evenEncoding n) = n ∧ 4 ≤ evenEncoding n := by
  by_cases hn4 : n = 4
  · subst n
    have h4 : evenEncoding 4 = 4 := by decide
    rw [h4]
    constructor
    · rw [decode]
      decide
    · decide
  obtain ⟨p, q, hp, hq, hpq, hsum, henc⟩ := encoding_factors h hn he
  have hp0 : p % 2 ≠ 0 := by
    intro hp0
    have hpt := prime_eq_two_of_mod_eq_zero hp hp0
    have hqt := prime_eq_two_of_mod_eq_zero hq (by omega)
    omega
  have hq0 : q % 2 ≠ 0 := by omega
  have hpodd : p % 2 = 1 := by omega
  have hqodd : q % 2 = 1 := by omega
  have hprod : 9 ≤ p * q :=
    Nat.mul_le_mul (show 3 ≤ p from by have := hp.two_le; omega)
      (show 3 ≤ q from by omega)
  rw [henc]
  exact ⟨(decode_odd_product hp hq hpq hpodd hqodd (by omega)).trans hsum, by omega⟩

end OMA.A104772

theorem OMA.solution : type_of% @OMA.S_oeis_a104772.main := by
  intro h n hn
  by_cases hs : n ≤ 2
  · interval_cases n <;> rw [encode, if_pos (by decide), decode] <;> decide
  by_cases he : n % 2 = 0
  · rw [encode, if_neg hs, if_pos he]
    exact (OMA.A104772.decode_even_encoding h (by omega) he).1
  · obtain ⟨hd, hk⟩ := OMA.A104772.decode_even_encoding h
      (n := n + 1) (by omega) (by omega)
    rw [encode, if_neg hs, if_neg he, OMA.A104772.decode_double hk, hd]
    omega
