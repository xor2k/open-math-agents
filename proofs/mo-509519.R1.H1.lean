import OMAReductions.R_mo_509519_R1
import Mathlib

namespace OMA.Step_mo_509519_R1_H1

open OMA.S_mo_509519

/-- A composite below the cutoff has a prime factor at most 362. -/
private def primeB (n : ℕ) : Bool :=
  if n ≤ 362 then decide n.Prime else Nat.gcd (Nat.factorial 362) n == 1

private theorem primeB_spec {n : ℕ} (hn : n < 131076) :
    primeB n = true ↔ n.Prime := by
  by_cases hs : n ≤ 362
  · simp [primeB, hs]
  rw [primeB, if_neg hs, beq_iff_eq]
  change Nat.Coprime (Nat.factorial 362) n ↔ n.Prime
  refine ⟨?_, fun hp => (hp.coprime_factorial_of_lt (by omega)).symm⟩
  intro h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hfac := Nat.minFac_prime (by omega : n ≠ 1)
  have hle : n.minFac ≤ 362 := by
    by_contra! hlarge
    have hm := Nat.mul_le_mul (show 363 ≤ n.minFac by omega)
      (show 363 ≤ n.minFac by omega)
    rw [pow_two] at hsq
    omega
  have hd := Nat.dvd_gcd (hfac.dvd_factorial.mpr hle) (Nat.minFac_dvd n)
  exact hfac.not_dvd_one (h ▸ hd)

private theorem nth_zero : Nat.nth Nat.Prime 0 = 2 := by
  have h : Nat.count Nat.Prime 2 = 0 := by decide
  simpa only [h] using Nat.nth_count Nat.prime_two

private theorem nth_one : Nat.nth Nat.Prime 1 = 3 := by
  have h : Nat.count Nat.Prime 3 = 1 := by decide
  simpa only [h] using Nat.nth_count Nat.prime_three

/-- The scan keeps the number of primes seen, the last prime, one plus the
largest gap, whether the last gap set a record, and whether every eligible
pair of gaps seen so far avoids consecutive records. -/
private structure Scan where
  count : ℕ
  last : ℕ
  high : ℕ
  record : Bool
  good : Bool

private def start : Scan := ⟨2, 3, 2, true, true⟩

private def step (n : ℕ) (s : Scan) : Scan :=
  if primeB n then
    let g := n - s.last
    let r := decide (s.high ≤ g)
    ⟨s.count + 1, n, max s.high (g + 1), r,
      s.good && (decide (s.count < 4) || !(s.record && r))⟩
  else s

/-- Scan the interval `[n, n + 2^k)` in order. -/
private def run : ℕ → ℕ → Scan → Scan
  | 0, n, s => step n s
  | k + 1, n, s => run k (n + 2 ^ k) (run k n s)

private structure Invariant (n : ℕ) (s : Scan) : Prop where
  count_eq : s.count = Nat.count Nat.Prime n
  count_ge : 2 ≤ s.count
  last_eq : s.last = Nat.nth Nat.Prime (s.count - 1)
  high_spec : ∀ d, s.high ≤ d ↔ ∀ j, j + 1 < s.count → gap j < d
  record_spec : s.record = true ↔ IsRecord (s.count - 2)
  good_spec : s.good = true → ∀ i, i + 2 < s.count → 2 ≤ i →
    ¬ (IsRecord i ∧ IsRecord (i + 1))

private theorem start_invariant : Invariant 4 start := by
  refine ⟨by decide, by decide, nth_one.symm, ?_, ?_, ?_⟩
  · have hg : gap 0 = 1 := by rw [gap, nth_zero, show (0 : ℕ) + 1 = 1 by rfl, nth_one]
    intro d
    change 2 ≤ d ↔ ∀ j, j + 1 < 2 → gap j < d
    constructor
    · intro hd j hj
      have : j = 0 := by omega
      subst j
      omega
    · intro h
      have := h 0 (by decide)
      omega
  · simp [start, IsRecord]
  · intro _ i hi
    change i + 2 < 2 at hi
    omega

private theorem step_invariant {n s} (hn : n < 131076) (hs : Invariant n s) :
    Invariant (n + 1) (step n s) := by
  rcases hs with ⟨hc, htwo, hlast, hhigh, hrecord, hgood⟩
  cases hb : primeB n
  · have hp : ¬ n.Prime := by
      intro hp
      rw [(primeB_spec hn).mpr hp] at hb
      contradiction
    rw [step, hb]
    exact ⟨by simpa [Nat.count_succ, hp] using hc, htwo, hlast, hhigh, hrecord, hgood⟩
  · have hp := (primeB_spec hn).mp hb
    have hnext : Nat.nth Nat.Prime s.count = n := by rw [hc, Nat.nth_count hp]
    have hg : n - s.last = gap (s.count - 1) := by
      rw [gap, hlast, show s.count - 1 + 1 = s.count by omega, hnext]
    have hr : decide (s.high ≤ n - s.last) = true ↔ IsRecord (s.count - 1) := by
      rw [decide_eq_true_eq, hg, hhigh]
      unfold IsRecord
      exact ⟨fun h j hj => h j (by omega), fun h j hj => h j (by omega)⟩
    rw [step, hb]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s.count + 1 = Nat.count Nat.Prime (n + 1)
      simp [Nat.count_succ, hp, hc]
    · change 2 ≤ s.count + 1
      omega
    · change n = Nat.nth Nat.Prime (s.count + 1 - 1)
      simpa using hnext.symm
    · intro d
      change max s.high (n - s.last + 1) ≤ d ↔ ∀ j, j + 1 < s.count + 1 → gap j < d
      rw [max_le_iff, hg, hhigh]
      constructor
      · rintro ⟨h, hg'⟩ j hj
        by_cases hj' : j + 1 < s.count
        · exact h j hj'
        · have : j = s.count - 1 := by omega
          subst j
          omega
      · intro h
        refine ⟨fun j hj => h j (by omega), ?_⟩
        have := h (s.count - 1) (by omega)
        omega
    · change decide (s.high ≤ n - s.last) = true ↔ IsRecord (s.count + 1 - 2)
      rwa [show s.count + 1 - 2 = s.count - 1 by omega]
    · change (s.good && (decide (s.count < 4) ||
        !(s.record && decide (s.high ≤ n - s.last)))) = true → _
      intro hcheck i hi hi₂
      change i + 2 < s.count + 1 at hi
      by_cases hi' : i + 2 < s.count
      · rw [Bool.and_eq_true] at hcheck
        exact hgood hcheck.1 i hi' hi₂
      · rintro ⟨ha, hb'⟩
        have hia : s.count - 2 = i := by omega
        have hib : s.count - 1 = i + 1 := by omega
        have ha' := hrecord.mpr (hia ▸ ha)
        have hb'' := hr.mpr (hib ▸ hb')
        have hn4 : ¬ s.count < 4 := by omega
        simp [ha', hb'', hn4] at hcheck

private theorem run_invariant {k n s} (hn : n + 2 ^ k ≤ 131076) (hs : Invariant n s) :
    Invariant (n + 2 ^ k) (run k n s) := by
  induction k generalizing n s with
  | zero =>
    simp only [pow_zero] at hn ⊢
    exact step_invariant (by omega) hs
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, ← Nat.add_assoc] at hn ⊢
    rw [run]
    exact ih hn (ih ((Nat.le_add_right _ _).trans hn) hs)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem scan_check :
    10002 ≤ (run 17 4 start).count ∧ (run 17 4 start).good = true := by decide +kernel

private theorem bounded : OMA.R_mo_509519_R1.H1 := by
  have hs := run_invariant (k := 17) (by decide : 4 + 2 ^ 17 ≤ 131076) start_invariant
  intro i hi hp
  have hi₂ : 2 ≤ i := by
    by_contra! h
    interval_cases i <;> simp only [nth_zero, nth_one] at hp <;> omega
  exact hs.good_spec scan_check.2 i (by have := scan_check.1; omega) hi₂

end OMA.Step_mo_509519_R1_H1

theorem OMA.solution : OMA.R_mo_509519_R1.H1 :=
  OMA.Step_mo_509519_R1_H1.bounded
