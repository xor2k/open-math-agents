import OMAReductions.R_oeis_a236358_R1
import Mathlib

/-! For `26 < n ≤ 1000`, an explicit `k` with `m = φ(k)/2 + φ(n-k)/12` an integer and
`2·3^m + 1` prime.  The primes `2·3^m+1` are certified by Lucas' criterion, since
`P - 1 = 2·3^m` has only the prime divisors 2 and 3. -/

namespace A236358

open OMA.S_oeis_a236358

/-- Square-and-multiply modular exponentiation, with a fuel bound on the bit length. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f + 1, a, e, M => if e = 0 then 1 else
      if e % 2 = 1 then a * pm f (a * a % M) (e / 2) M % M else pm f (a * a % M) (e / 2) M

lemma pm_spec (f : ℕ) : ∀ (a e M : ℕ), 1 < M → e < 2 ^ f → pm f a e M = a ^ e % M := by
  induction f with
  | zero =>
    intro a e M hM he
    have : e = 0 := by simpa using he
    subst this; simp [pm, Nat.mod_eq_of_lt hM]
  | succ f ih =>
    intro a e M hM he
    simp only [pm]
    by_cases h0 : e = 0
    · subst h0; simp [Nat.mod_eq_of_lt hM]
    · have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have key : a ^ e = (a * a) ^ (e / 2) * a ^ (e % 2) := by
        rw [← sq, ← pow_mul, ← pow_add]; congr 1; omega
      rw [if_neg h0, ih _ _ _ hM hlt]
      have hp : (a * a % M) ^ (e / 2) % M = (a * a) ^ (e / 2) % M := (Nat.pow_mod _ _ _).symm
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1, Nat.mul_mod_mod, key, h1, pow_one, Nat.mul_comm a]
        exact Nat.ModEq.mul_right a hp
      · have : e % 2 = 0 := by omega
        rw [if_neg h1, key, this, pow_zero, Nat.mul_one]
        exact hp

lemma lucas23 (m a : ℕ) (hm : 1 ≤ m)
    (h1 : pm 128 a (2 * 3 ^ m) (2 * 3 ^ m + 1) = 1)
    (h2 : pm 128 a (3 ^ m) (2 * 3 ^ m + 1) ≠ 1)
    (h3 : pm 128 a (2 * 3 ^ (m - 1)) (2 * 3 ^ m + 1) ≠ 1)
    (hb : 2 * 3 ^ m < 2 ^ 128) :
    (2 * 3 ^ m + 1).Prime := by
  have hpos : 0 < 3 ^ m := by positivity
  have : NeZero (2 * 3 ^ m + 1) := ⟨by omega⟩
  have key : ∀ e : ℕ, ((a : ZMod (2 * 3 ^ m + 1)) ^ e = 1 ↔ a ^ e % (2 * 3 ^ m + 1) = 1) := by
    intro e
    have hlt : 1 < 2 * 3 ^ m + 1 := by omega
    have h := ZMod.natCast_eq_natCast_iff' (a ^ e) 1 (2 * 3 ^ m + 1)
    rw [Nat.cast_pow, Nat.cast_one, Nat.one_mod_eq_one.2 (by omega)] at h
    rw [h]
  apply lucas_primality (2 * 3 ^ m + 1) (a : ZMod (2 * 3 ^ m + 1))
  · have hd : 2 * 3 ^ m + 1 - 1 = 2 * 3 ^ m := by omega
    rw [hd]
    rw [pm_spec 128 _ _ _ (by omega) (by omega)] at h1
    exact (key _).2 h1
  · intro q hq hqd
    have hd : 2 * 3 ^ m + 1 - 1 = 2 * 3 ^ m := by omega
    rw [hd] at hqd ⊢
    have hq23 : q = 2 ∨ q = 3 := by
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h))
    rcases hq23 with rfl | rfl
    · rw [show 2 * 3 ^ m / 2 = 3 ^ m by omega]
      rw [pm_spec 128 _ _ _ (by omega) (by omega)] at h2
      exact fun h => h2 ((key _).1 h)
    · have : 2 * 3 ^ m / 3 = 2 * 3 ^ (m - 1) := by
        obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]; omega
      rw [this]
      rw [pm_spec 128 _ _ _ (by omega) (by omega)] at h3
      exact fun h => h3 ((key _).1 h)

lemma prime_2 : (2 * 3 ^ 2 + 1).Prime :=
  lucas23 2 2 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_4 : (2 * 3 ^ 4 + 1).Prime :=
  lucas23 4 2 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_5 : (2 * 3 ^ 5 + 1).Prime :=
  lucas23 5 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_6 : (2 * 3 ^ 6 + 1).Prime :=
  lucas23 6 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_9 : (2 * 3 ^ 9 + 1).Prime :=
  lucas23 9 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_16 : (2 * 3 ^ 16 + 1).Prime :=
  lucas23 16 2 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_17 : (2 * 3 ^ 17 + 1).Prime :=
  lucas23 17 5 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_30 : (2 * 3 ^ 30 + 1).Prime :=
  lucas23 30 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_54 : (2 * 3 ^ 54 + 1).Prime :=
  lucas23 54 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_57 : (2 * 3 ^ 57 + 1).Prime :=
  lucas23 57 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
lemma prime_60 : (2 * 3 ^ 60 + 1).Prime :=
  lucas23 60 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
def check (n k m : ℕ) : Bool :=
  decide (0 < k) && decide (k < n) && decide (6 * Nat.totient k + Nat.totient (n - k) = 12 * m) &&
    [2,4,5,6,9,16,17,30,54,57,60].contains m

lemma prime_of_mem {m : ℕ} (h : [2,4,5,6,9,16,17,30,54,57,60].contains m = true) : (2 * 3 ^ m + 1).Prime := by
  simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_4
  · exact prime_5
  · exact prime_6
  · exact prime_9
  · exact prime_16
  · exact prime_17
  · exact prime_30
  · exact prime_54
  · exact prime_57
  · exact prime_60

lemma P_of_check {n k m : ℕ} (h : check n k m = true) : P n k := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h3]; exact Dvd.intro m rfl
  · rw [h3, show 12 * m / 12 = m by omega]; exact prime_of_mem h4

def ks : List ℕ := [6, 1, 2, 4, 3, 4, 7, 6, 7, 15, 9, 17, 1, 2, 4, 6, 6, 1, 3, 4, 8, 6, 7, 1, 2, 7, 8, 18, 1, 2, 5, 16, 7, 3, 4, 10, 6, 8, 8, 3, 4, 12, 6, 14, 6, 30, 10, 18, 5, 20, 3, 4, 3, 4, 5, 6, 5, 12, 7, 8, 1, 2, 5, 12, 7, 8, 9, 10, 5, 12, 7, 8, 1, 2, 4, 12, 4, 14, 6, 16, 3, 3, 4, 6, 3, 4, 5, 6, 3, 4, 3, 4, 5, 6, 7, 8, 9, 10, 3, 12, 3, 4, 3, 4, 5, 6, 3, 4, 1, 6, 8, 12, 10, 10, 11, 12, 3, 4, 5, 6, 3, 4, 5, 6, 11, 8, 7, 10, 7, 12, 3, 4, 3, 4, 5, 6, 1, 2, 35, 10, 11, 12, 15, 16, 3, 4, 5, 6, 18, 8, 5, 10, 11, 12, 26, 10, 3, 4, 5, 6, 6, 8, 3, 4, 9, 6, 40, 90, 39, 14, 3, 3, 4, 6, 3, 4, 28, 6, 20, 10, 1, 2, 23, 24, 3, 4, 3, 4, 5, 6, 42, 8, 36, 10, 11, 12, 7, 56, 9, 32, 3, 4, 7, 6, 9, 22, 18, 18, 7, 14, 9, 13, 20, 18, 3, 4, 9, 6, 35, 18, 25, 14, 30, 5, 14, 18, 8, 60, 10, 32, 12, 34, 7, 44, 9, 52, 3, 4, 21, 6, 33, 10, 8, 12, 10, 28, 12, 26, 14, 28, 7, 40, 9, 36, 13, 3, 3, 4, 6, 6, 8, 18, 16, 22, 3, 4, 20, 6, 25, 38, 17, 60, 5, 3, 4, 8, 6, 10, 17, 12, 15, 16, 3, 4, 15, 6, 19, 28, 3, 4, 65, 6, 15, 16, 7, 30, 7, 20, 9, 30, 33, 14, 17, 14, 16, 18, 11, 18, 20, 26, 22, 28, 3, 4, 17, 6, 21, 22, 7, 34, 9, 54, 5, 42, 7, 8, 17, 10, 19, 12, 69, 14, 17, 48, 4, 18, 3, 4, 3, 6, 5, 6, 34, 34, 21, 60, 49, 12, 11, 26, 17, 28, 13, 16, 11, 40, 48, 20, 13, 16, 21, 24, 3, 20, 3, 26, 3, 4, 15, 6, 5, 26, 1, 8, 9, 10, 52, 12, 55, 14, 17, 36, 13, 30, 5, 34, 11, 8, 9, 10, 21, 12, 3, 60, 3, 4, 3, 4, 11, 6, 13, 10, 44, 40, 276, 36, 63, 35, 5, 22, 3, 4, 5, 6, 54, 12, 11, 10, 3, 4, 15, 16, 11, 60, 3, 20, 15, 16, 11, 24, 51, 20, 15, 16, 56, 24, 13, 20, 31, 22, 11, 24, 37, 64, 15, 16, 44, 30, 13, 20, 29, 28, 3, 24, 7, 6, 9, 16, 26, 30, 16, 14, 15, 28, 20, 18, 16, 20, 5, 7, 7, 8, 9, 10, 24, 12, 14, 42, 29, 58, 18, 18, 44, 80, 104, 74, 25, 76, 11, 150, 34, 74, 15, 16, 5, 9, 3, 8, 9, 10, 5, 12, 7, 8, 9, 10, 39, 12, 4, 14, 6, 50, 44, 18, 37, 74, 60, 76, 50, 38, 111, 66, 29, 25, 11, 108, 17, 64, 15, 16, 11, 33, 102, 20, 3, 4, 3, 6, 115, 20, 35, 10, 44, 24, 39, 78, 51, 7, 50, 30, 37, 58, 3, 4, 11, 6, 28, 48, 15, 16, 76, 6, 29, 20, 36, 22, 5, 24, 7, 8, 3, 4, 5, 6, 97, 8, 57, 10, 13, 12, 33, 90, 63, 26, 26, 28, 21, 5, 3, 4, 8, 6, 10, 28, 12, 50, 72, 50, 31, 22, 3, 4, 21, 6, 18, 34, 63, 26, 25, 28, 78, 40, 51, 38, 11, 16, 15, 16, 15, 16, 15, 16, 33, 20, 40, 22, 8, 24, 10, 24, 12, 30, 7, 30, 9, 30, 59, 44, 36, 14, 21, 80, 61, 18, 42, 26, 50, 28, 3, 4, 93, 6, 5, 45, 165, 8, 33, 10, 77, 12, 17, 42, 35, 102, 15, 16, 5, 44, 24, 8, 8, 10, 45, 12, 3, 4, 30, 6, 39, 30, 28, 120, 72, 40, 45, 17, 78, 57, 36, 66, 3, 4, 35, 6, 42, 56, 3, 4, 25, 6, 20, 7, 45, 58, 24, 78, 33, 136, 14, 52, 35, 72, 18, 5, 13, 31, 8, 44, 10, 154, 12, 116, 21, 50, 21, 3, 13, 26, 6, 26, 15, 16, 5, 228, 21, 8, 25, 10, 33, 12, 80, 28, 25, 42, 33, 30, 13, 72, 20, 36, 33, 58, 24, 78, 19, 42, 3, 4, 30, 6, 112, 28, 5, 5, 35, 8, 19, 10, 25, 12, 12, 66, 24, 38, 27, 42, 33, 66, 15, 16, 53, 52, 29, 20, 64, 38, 111, 24, 74, 54, 5, 35, 117, 8, 17, 10, 93, 12, 33, 70, 99, 54, 3, 4, 156, 6, 35, 78, 52, 32, 39, 34, 43, 84, 67, 50, 3, 4, 17, 6, 91, 17, 39, 52, 38, 48, 8, 56, 45, 19, 12, 66, 41, 32, 78, 34, 32, 60, 5, 56, 54, 8, 29, 10, 40, 12, 55, 190, 38, 48, 13, 148, 48, 70, 80, 72, 25, 124, 21, 13, 81, 60, 13, 26, 33, 28, 74, 84, 20, 134, 21, 58, 24, 36, 13, 26, 37, 28, 30, 42, 70, 50, 21, 19, 105, 36, 53, 26, 42, 28, 11, 42, 58, 38, 111, 25, 13, 36, 13, 112, 108, 22, 20, 42, 13, 128, 21, 7, 14, 26, 61, 26, 21, 28, 14, 39, 52, 26, 18, 28, 8, 36, 13, 50, 12, 42, 69, 36, 25, 128, 15, 16, 56, 42, 22, 20, 15, 16, 51, 24, 4, 20, 15, 16, 61, 24, 58, 20, 72, 92, 67, 24, 7, 50, 9, 13, 17, 30, 5, 14, 9, 8, 77, 10, 85, 12, 29, 80, 26, 18, 28, 32, 37, 34]
def ms : List ℕ := [2, 2, 2, 2, 2, 2, 4, 2, 4, 5, 4, 9, 2, 2, 4, 2, 4, 4, 2, 2, 4, 2, 4, 4, 4, 5, 4, 4, 2, 2, 4, 5, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 5, 5, 5, 5, 5, 4, 6, 4, 4, 4, 4, 5, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 5, 4, 4, 4, 5, 4, 4, 4, 9, 4, 6, 5, 6, 6, 5, 5, 5, 5, 4, 4, 5, 4, 5, 5, 4, 4, 5, 4, 6, 5, 6, 5, 6, 5, 6, 6, 4, 4, 5, 4, 5, 5, 6, 5, 9, 5, 9, 6, 9, 6, 5, 5, 6, 5, 5, 5, 6, 5, 9, 6, 9, 6, 9, 6, 6, 6, 5, 5, 6, 5, 5, 5, 16, 6, 9, 6, 9, 9, 5, 5, 6, 5, 16, 6, 9, 6, 9, 6, 16, 9, 5, 5, 6, 5, 16, 6, 6, 6, 9, 6, 16, 16, 16, 9, 9, 9, 9, 9, 6, 6, 16, 6, 16, 9, 9, 9, 16, 9, 9, 9, 5, 5, 6, 5, 16, 6, 16, 6, 9, 6, 9, 16, 9, 16, 9, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 16, 16, 9, 9, 9, 9, 9, 16, 9, 16, 9, 16, 16, 16, 9, 16, 16, 16, 16, 16, 16, 9, 16, 9, 16, 9, 9, 16, 9, 16, 9, 16, 9, 16, 16, 16, 16, 17, 16, 9, 16, 9, 16, 17, 16, 9, 9, 16, 9, 17, 9, 16, 16, 9, 9, 16, 9, 16, 16, 16, 16, 9, 16, 16, 9, 16, 9, 16, 9, 16, 16, 9, 9, 16, 9, 16, 16, 9, 9, 30, 9, 16, 16, 16, 16, 16, 16, 16, 16, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 16, 9, 9, 17, 9, 17, 16, 16, 16, 16, 16, 16, 16, 17, 16, 16, 16, 17, 16, 30, 17, 17, 16, 17, 17, 9, 9, 16, 9, 17, 16, 30, 16, 16, 16, 30, 17, 17, 16, 16, 16, 16, 16, 17, 17, 30, 16, 16, 16, 16, 16, 17, 16, 17, 16, 9, 9, 16, 9, 16, 16, 17, 16, 17, 16, 30, 16, 30, 17, 16, 16, 16, 16, 16, 17, 16, 16, 17, 16, 16, 16, 17, 16, 16, 16, 9, 9, 16, 9, 17, 17, 30, 16, 54, 16, 30, 30, 16, 16, 16, 16, 17, 16, 30, 16, 17, 17, 17, 17, 16, 16, 17, 16, 17, 16, 16, 16, 17, 16, 30, 16, 16, 16, 30, 16, 16, 16, 30, 17, 17, 16, 30, 30, 16, 16, 30, 16, 16, 16, 30, 16, 17, 16, 16, 17, 16, 16, 30, 16, 30, 16, 17, 16, 30, 16, 30, 17, 16, 30, 17, 16, 17, 16, 30, 16, 30, 16, 30, 30, 30, 17, 30, 30, 54, 30, 30, 30, 17, 30, 30, 30, 16, 16, 16, 30, 17, 16, 17, 16, 16, 16, 17, 16, 17, 16, 30, 16, 30, 17, 30, 30, 30, 17, 30, 30, 30, 30, 30, 30, 54, 30, 30, 30, 17, 30, 30, 30, 16, 16, 17, 30, 54, 16, 16, 16, 17, 16, 54, 16, 30, 17, 30, 16, 30, 30, 30, 30, 30, 16, 30, 30, 17, 17, 17, 17, 30, 30, 16, 16, 54, 17, 30, 16, 30, 17, 16, 16, 17, 16, 16, 16, 17, 16, 60, 17, 30, 17, 30, 17, 30, 30, 30, 30, 30, 30, 30, 30, 17, 17, 30, 17, 30, 30, 30, 30, 54, 30, 30, 30, 17, 17, 30, 17, 54, 30, 30, 30, 30, 30, 54, 30, 30, 30, 17, 30, 30, 30, 16, 16, 30, 30, 30, 16, 54, 17, 30, 16, 30, 30, 30, 30, 30, 16, 30, 30, 54, 30, 54, 30, 30, 30, 54, 30, 54, 30, 54, 30, 17, 17, 54, 17, 30, 54, 54, 30, 30, 30, 54, 30, 30, 30, 30, 30, 30, 30, 30, 30, 54, 30, 54, 30, 30, 30, 30, 30, 60, 30, 30, 30, 54, 30, 54, 30, 30, 54, 54, 54, 54, 30, 17, 17, 30, 17, 54, 30, 17, 17, 30, 17, 54, 54, 30, 30, 54, 30, 30, 54, 54, 30, 30, 30, 54, 30, 30, 54, 30, 30, 30, 54, 30, 54, 30, 30, 30, 54, 30, 30, 54, 30, 30, 30, 30, 54, 30, 30, 30, 30, 30, 30, 54, 30, 30, 30, 30, 30, 30, 30, 54, 30, 30, 30, 54, 30, 30, 30, 17, 17, 54, 17, 54, 30, 30, 54, 30, 30, 30, 30, 30, 30, 54, 30, 54, 30, 30, 30, 30, 30, 30, 30, 54, 30, 30, 30, 57, 30, 54, 30, 54, 30, 30, 54, 54, 30, 30, 30, 54, 30, 30, 30, 54, 30, 30, 30, 54, 30, 30, 30, 54, 30, 30, 30, 54, 30, 54, 30, 17, 17, 30, 17, 54, 54, 30, 30, 54, 30, 54, 30, 30, 54, 54, 30, 54, 30, 54, 30, 54, 30, 30, 30, 54, 30, 30, 30, 54, 30, 54, 54, 54, 30, 30, 60, 54, 30, 60, 30, 30, 54, 30, 54, 57, 30, 30, 30, 30, 30, 54, 30, 54, 54, 30, 30, 54, 30, 30, 30, 54, 30, 54, 30, 57, 30, 30, 54, 54, 30, 54, 30, 54, 30, 30, 30, 54, 30, 54, 54, 30, 30, 30, 54, 54, 30, 54, 30, 30, 54, 30, 54, 54, 30, 54, 30, 30, 30, 54, 54, 57, 30, 54, 30, 54, 30, 30, 30, 54, 30, 54, 30, 30, 54, 30, 30, 54, 30, 57, 30, 30, 30, 54, 30, 54, 30, 30, 30, 54, 30, 54, 30, 54, 54, 57, 30, 30, 30, 30, 54, 30, 30, 30, 30, 30, 30, 54, 30, 57, 30, 54, 54, 54, 30, 54, 30, 54, 30]

lemma chunk0 : ∀ i < 100, 0 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma chunk1 : ∀ i < 200, 100 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma chunk2 : ∀ i < 300, 200 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma chunk3 : ∀ i < 400, 300 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma chunk4 : ∀ i < 500, 400 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma chunk5 : ∀ i < 600, 500 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma chunk6 : ∀ i < 700, 600 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma chunk7 : ∀ i < 800, 700 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma chunk8 : ∀ i < 900, 800 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma chunk9 : ∀ i < 974, 900 ≤ i → check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  decide +kernel
lemma all_check (i : ℕ) (hi : i < 974) : check (i + 27) (ks.getD i 0) (ms.getD i 0) = true := by
  by_cases h0 : i < 100
  · exact chunk0 i h0 (by omega)
  by_cases h1 : i < 200
  · exact chunk1 i h1 (by omega)
  by_cases h2 : i < 300
  · exact chunk2 i h2 (by omega)
  by_cases h3 : i < 400
  · exact chunk3 i h3 (by omega)
  by_cases h4 : i < 500
  · exact chunk4 i h4 (by omega)
  by_cases h5 : i < 600
  · exact chunk5 i h5 (by omega)
  by_cases h6 : i < 700
  · exact chunk6 i h6 (by omega)
  by_cases h7 : i < 800
  · exact chunk7 i h7 (by omega)
  by_cases h8 : i < 900
  · exact chunk8 i h8 (by omega)
  by_cases h9 : i < 974
  · exact chunk9 i h9 (by omega)
  omega

theorem H1_holds : ∀ n : ℕ, 26 < n → n ≤ 1000 → 0 < a n := by
  intro n hn hle
  have hP := P_of_check (all_check (n - 27) (by omega))
  rw [show n - 27 + 27 = n by omega] at hP
  have hfin : {t : ℕ | P n t}.Finite :=
    (Set.finite_Iio n).subset (fun t ht => ht.2.1)
  exact (Set.ncard_pos hfin).2 ⟨_, hP⟩

end A236358

theorem OMA.solution : OMA.R_oeis_a236358_R1.H1 := A236358.H1_holds
