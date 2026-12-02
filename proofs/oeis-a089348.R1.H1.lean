import OMAReductions.R_oeis_a089348_R1
import Mathlib

namespace OMA.A089348Aux
open OMA.S_oeis_a089348

lemma key (n : ℕ) (h : ∃ k, k < n ∧ 0 < k ∧ Nat.Prime (10 * k * n + 1)) : a n < 10 * n ^ 2 + 1 := by
  obtain ⟨k, hk, hk0, hp⟩ := h
  have hmem : 10 * k * n + 1 ∈ {p : ℕ | Nat.Prime p ∧ ∃ k : ℕ, 0 < k ∧ p = 10 * k * n + 1} := ⟨hp, k, hk0, rfl⟩
  have h1 : a n ≤ 10 * k * n + 1 := Nat.sInf_le hmem
  have h3 : 10 * k * n + 1 < 10 * n ^ 2 + 1 := by nlinarith
  omega

def noDiv (p d : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => decide (p < d * d) || (decide (p % d ≠ 0) && noDiv p (d + 1) f)

lemma noDiv_sound (p : ℕ) : ∀ f d : ℕ, noDiv p d f = true →
    ∀ m, d ≤ m → m < d + f → m * m ≤ p → p % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2; omega
  | succ f ih =>
    intro d h m h1 h2 h3
    simp only [noDiv, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h'⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h4
      · exact h
      · exact ih (d + 1) h' m h4 (by omega) h3

def isP (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p 2 10000

lemma isP_sound (p : ℕ) (hb : p < 100000000) (h : isP p = true) : Nat.Prime p := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have hd := Nat.minFac_dvd p
  have hge := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hlt : p.minFac < 10000 := by
    by_contra hh
    push Not at hh
    have : 10000 * 10000 ≤ p.minFac ^ 2 := by nlinarith
    omega
  have := noDiv_sound p _ 2 h p.minFac hge (by omega) (by nlinarith)
  exact this (Nat.mod_eq_zero_of_dvd hd)

def find (n k : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 => isP (10 * k * n + 1) || find n (k + 1) f

lemma find_sound (n : ℕ) (hn : n ≤ 3000) : ∀ f k : ℕ, find n k f = true → 0 < k → k + f ≤ n →
    ∃ j, j < n ∧ 0 < j ∧ Nat.Prime (10 * j * n + 1) := by
  intro f
  induction f with
  | zero => intro k h; simp [find] at h
  | succ f ih =>
    intro k h hk hf
    simp only [find, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨k, by omega, hk, isP_sound _ ?_ h⟩
      have : 10 * k * n ≤ 10 * 3000 * 3000 := by
        have : k ≤ 3000 := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 10 this) hn
      omega
    · exact ih (k + 1) h (by omega) (by omega)

def chunk (a : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => find a 1 (a - 1) && chunk (a + 1) c

lemma chunk_sound (c : ℕ) : ∀ a : ℕ, chunk a c = true → ∀ n, a ≤ n → n < a + c → n ≤ 3000 → 3 ≤ a →
    ∃ j, j < n ∧ 0 < j ∧ Nat.Prime (10 * j * n + 1) := by
  induction c with
  | zero => intro a _ n h1 h2; omega
  | succ c ih =>
    intro a h n h1 h2 h3 h4
    simp only [chunk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with hn | h5
    · subst hn
      exact find_sound _ h3 (_ - 1) 1 h.1 (by omega) (by omega)
    · exact ih (a + 1) h.2 n h5 (by omega) h3 (by omega)

lemma chunk0 : chunk 3 100 = true := by
  decide +kernel

lemma chunk1 : chunk 103 100 = true := by
  decide +kernel

lemma chunk2 : chunk 203 100 = true := by
  decide +kernel

lemma chunk3 : chunk 303 100 = true := by
  decide +kernel

lemma chunk4 : chunk 403 100 = true := by
  decide +kernel

lemma chunk5 : chunk 503 100 = true := by
  decide +kernel

lemma chunk6 : chunk 603 100 = true := by
  decide +kernel

lemma chunk7 : chunk 703 100 = true := by
  decide +kernel

lemma chunk8 : chunk 803 100 = true := by
  decide +kernel

lemma chunk9 : chunk 903 100 = true := by
  decide +kernel

lemma chunk10 : chunk 1003 100 = true := by
  decide +kernel

lemma chunk11 : chunk 1103 100 = true := by
  decide +kernel

lemma chunk12 : chunk 1203 100 = true := by
  decide +kernel

lemma chunk13 : chunk 1303 100 = true := by
  decide +kernel

lemma chunk14 : chunk 1403 100 = true := by
  decide +kernel

lemma chunk15 : chunk 1503 100 = true := by
  decide +kernel

lemma chunk16 : chunk 1603 100 = true := by
  decide +kernel

lemma chunk17 : chunk 1703 100 = true := by
  decide +kernel

lemma chunk18 : chunk 1803 100 = true := by
  decide +kernel

lemma chunk19 : chunk 1903 100 = true := by
  decide +kernel

lemma chunk20 : chunk 2003 100 = true := by
  decide +kernel

lemma chunk21 : chunk 2103 100 = true := by
  decide +kernel

lemma chunk22 : chunk 2203 100 = true := by
  decide +kernel

lemma chunk23 : chunk 2303 100 = true := by
  decide +kernel

lemma chunk24 : chunk 2403 100 = true := by
  decide +kernel

lemma chunk25 : chunk 2503 100 = true := by
  decide +kernel

lemma chunk26 : chunk 2603 100 = true := by
  decide +kernel

lemma chunk27 : chunk 2703 100 = true := by
  decide +kernel

lemma chunk28 : chunk 2803 100 = true := by
  decide +kernel

lemma chunk29 : chunk 2903 98 = true := by
  decide +kernel

end OMA.A089348Aux

theorem OMA.solution : OMA.R_oeis_a089348_R1.H1 := by
  intro n h3 h4
  apply OMA.A089348Aux.key
  by_cases hc0 : n < 103
  · exact OMA.A089348Aux.chunk_sound 100 3 OMA.A089348Aux.chunk0 n (by omega) (by omega) h4 (by omega)
  by_cases hc1 : n < 203
  · exact OMA.A089348Aux.chunk_sound 100 103 OMA.A089348Aux.chunk1 n (by omega) (by omega) h4 (by omega)
  by_cases hc2 : n < 303
  · exact OMA.A089348Aux.chunk_sound 100 203 OMA.A089348Aux.chunk2 n (by omega) (by omega) h4 (by omega)
  by_cases hc3 : n < 403
  · exact OMA.A089348Aux.chunk_sound 100 303 OMA.A089348Aux.chunk3 n (by omega) (by omega) h4 (by omega)
  by_cases hc4 : n < 503
  · exact OMA.A089348Aux.chunk_sound 100 403 OMA.A089348Aux.chunk4 n (by omega) (by omega) h4 (by omega)
  by_cases hc5 : n < 603
  · exact OMA.A089348Aux.chunk_sound 100 503 OMA.A089348Aux.chunk5 n (by omega) (by omega) h4 (by omega)
  by_cases hc6 : n < 703
  · exact OMA.A089348Aux.chunk_sound 100 603 OMA.A089348Aux.chunk6 n (by omega) (by omega) h4 (by omega)
  by_cases hc7 : n < 803
  · exact OMA.A089348Aux.chunk_sound 100 703 OMA.A089348Aux.chunk7 n (by omega) (by omega) h4 (by omega)
  by_cases hc8 : n < 903
  · exact OMA.A089348Aux.chunk_sound 100 803 OMA.A089348Aux.chunk8 n (by omega) (by omega) h4 (by omega)
  by_cases hc9 : n < 1003
  · exact OMA.A089348Aux.chunk_sound 100 903 OMA.A089348Aux.chunk9 n (by omega) (by omega) h4 (by omega)
  by_cases hc10 : n < 1103
  · exact OMA.A089348Aux.chunk_sound 100 1003 OMA.A089348Aux.chunk10 n (by omega) (by omega) h4 (by omega)
  by_cases hc11 : n < 1203
  · exact OMA.A089348Aux.chunk_sound 100 1103 OMA.A089348Aux.chunk11 n (by omega) (by omega) h4 (by omega)
  by_cases hc12 : n < 1303
  · exact OMA.A089348Aux.chunk_sound 100 1203 OMA.A089348Aux.chunk12 n (by omega) (by omega) h4 (by omega)
  by_cases hc13 : n < 1403
  · exact OMA.A089348Aux.chunk_sound 100 1303 OMA.A089348Aux.chunk13 n (by omega) (by omega) h4 (by omega)
  by_cases hc14 : n < 1503
  · exact OMA.A089348Aux.chunk_sound 100 1403 OMA.A089348Aux.chunk14 n (by omega) (by omega) h4 (by omega)
  by_cases hc15 : n < 1603
  · exact OMA.A089348Aux.chunk_sound 100 1503 OMA.A089348Aux.chunk15 n (by omega) (by omega) h4 (by omega)
  by_cases hc16 : n < 1703
  · exact OMA.A089348Aux.chunk_sound 100 1603 OMA.A089348Aux.chunk16 n (by omega) (by omega) h4 (by omega)
  by_cases hc17 : n < 1803
  · exact OMA.A089348Aux.chunk_sound 100 1703 OMA.A089348Aux.chunk17 n (by omega) (by omega) h4 (by omega)
  by_cases hc18 : n < 1903
  · exact OMA.A089348Aux.chunk_sound 100 1803 OMA.A089348Aux.chunk18 n (by omega) (by omega) h4 (by omega)
  by_cases hc19 : n < 2003
  · exact OMA.A089348Aux.chunk_sound 100 1903 OMA.A089348Aux.chunk19 n (by omega) (by omega) h4 (by omega)
  by_cases hc20 : n < 2103
  · exact OMA.A089348Aux.chunk_sound 100 2003 OMA.A089348Aux.chunk20 n (by omega) (by omega) h4 (by omega)
  by_cases hc21 : n < 2203
  · exact OMA.A089348Aux.chunk_sound 100 2103 OMA.A089348Aux.chunk21 n (by omega) (by omega) h4 (by omega)
  by_cases hc22 : n < 2303
  · exact OMA.A089348Aux.chunk_sound 100 2203 OMA.A089348Aux.chunk22 n (by omega) (by omega) h4 (by omega)
  by_cases hc23 : n < 2403
  · exact OMA.A089348Aux.chunk_sound 100 2303 OMA.A089348Aux.chunk23 n (by omega) (by omega) h4 (by omega)
  by_cases hc24 : n < 2503
  · exact OMA.A089348Aux.chunk_sound 100 2403 OMA.A089348Aux.chunk24 n (by omega) (by omega) h4 (by omega)
  by_cases hc25 : n < 2603
  · exact OMA.A089348Aux.chunk_sound 100 2503 OMA.A089348Aux.chunk25 n (by omega) (by omega) h4 (by omega)
  by_cases hc26 : n < 2703
  · exact OMA.A089348Aux.chunk_sound 100 2603 OMA.A089348Aux.chunk26 n (by omega) (by omega) h4 (by omega)
  by_cases hc27 : n < 2803
  · exact OMA.A089348Aux.chunk_sound 100 2703 OMA.A089348Aux.chunk27 n (by omega) (by omega) h4 (by omega)
  by_cases hc28 : n < 2903
  · exact OMA.A089348Aux.chunk_sound 100 2803 OMA.A089348Aux.chunk28 n (by omega) (by omega) h4 (by omega)
  by_cases hc29 : n < 3001
  · exact OMA.A089348Aux.chunk_sound 98 2903 OMA.A089348Aux.chunk29 n (by omega) (by omega) h4 (by omega)
  omega
