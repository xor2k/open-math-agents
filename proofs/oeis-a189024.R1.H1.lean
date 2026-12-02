import OMAReductions.R_oeis_a189024_R1
import Mathlib

namespace A189024H

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if p < d * d then true else (p % d != 0 && noDiv p (d + 1) f)

lemma noDiv_spec (p f : ℕ) : ∀ d, noDiv p d f = true → p < (d + f) * (d + f) →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  induction f with
  | zero => intro d _ h m h1 h2; simp at h; nlinarith
  | succ f ih =>
    intro d h hlt m h1 h2 hdvd
    simp only [noDiv] at h
    split_ifs at h with hc
    · nlinarith
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hlt) m h1 h2 hdvd

def pb (p : ℕ) : Bool := 2 ≤ p && noDiv p 2 p

lemma pb_prime (p : ℕ) (h : pb p = true) : p.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hle => noDiv_spec p p 2 h.2 (by nlinarith) m hm ?_⟩
  exact Nat.le_sqrt.1 hle

def fnd (n : ℕ) : ℕ → Bool
  | 0 => false
  | c + 1 => (c * c < n && c ≤ n && pb (n - c)) || fnd n c

lemma fnd_spec (n c : ℕ) (h : fnd n c = true) : ∃ c', c' * c' < n ∧ c' ≤ n ∧ (n - c').Prime := by
  induction c with
  | zero => simp [fnd] at h
  | succ c ih =>
    simp only [fnd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨c, h1, h2, pb_prime _ h3⟩
    · exact ih h

def allOk (a : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => fnd a 80 && allOk (a + 1) c

lemma allOk_spec (c : ℕ) : ∀ a, allOk a c = true → ∀ n, a ≤ n → n < a + c → fnd n 80 = true := by
  induction c with
  | zero => intro a _ n h1 h2; omega
  | succ c ih =>
    intro a h n h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih (a + 1) h.2 n h1 (by omega)

theorem c0 : allOk 127 1000 = true := by decide +kernel
theorem c1 : allOk 1127 1000 = true := by decide +kernel
theorem c2 : allOk 2127 1000 = true := by decide +kernel
theorem c3 : allOk 3127 1000 = true := by decide +kernel
theorem c4 : allOk 4127 874 = true := by decide +kernel

end A189024H

open A189024H in
theorem OMA.solution : OMA.R_oeis_a189024_R1.H1 := by
  intro n h1 h2
  have hok : fnd n 80 = true := by
    by_cases h0 : n < 1127
    · exact allOk_spec _ _ c0 n (by omega) (by omega)
    by_cases h1 : n < 2127
    · exact allOk_spec _ _ c1 n (by omega) (by omega)
    by_cases h2 : n < 3127
    · exact allOk_spec _ _ c2 n (by omega) (by omega)
    by_cases h3 : n < 4127
    · exact allOk_spec _ _ c3 n (by omega) (by omega)
    by_cases h4 : n < 5001
    · exact allOk_spec _ _ c4 n (by omega) (by omega)
    omega
  obtain ⟨c, hc1, hc2, hp⟩ := fnd_spec _ _ hok
  refine ⟨n - c, hp, ?_, Nat.sub_le _ _⟩
  rw [Nat.cast_sub hc2]
  have : (c : ℝ) < Real.sqrt n := by
    rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast (by nlinarith : c ^ 2 < n)
  linarith
