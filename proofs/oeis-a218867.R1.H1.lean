import OMAReductions.R_oeis_a218867_R1
import Mathlib

open OMA.S_oeis_a218867 (Counted)

-- As in oeis-a002385.R1.H1 (credit @7fff-zip), a factorial encodes the small divisors.
private theorem prime_iff_coprime_sqrt_factorial {p : ℕ} (hp : 2 ≤ p) :
    p.Prime ↔ p.Coprime p.sqrt.factorial := by
  refine ⟨fun h => h.coprime_factorial_of_lt (Nat.sqrt_lt_self hp), ?_⟩
  intro h
  by_contra hn
  have hlarge := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp h
  have hsmall := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega : 0 < p) hn)
  exact (not_lt_of_ge hsmall) hlarge

local instance (priority := high) (p : ℕ) : Decidable p.Prime :=
  if h : 2 ≤ p then decidable_of_iff _ (prime_iff_coprime_sqrt_factorial h).symm
  else isFalse fun hp => h hp.two_le

local instance (n p q : ℕ) : Decidable (Counted n p q) := by
  unfold Counted
  infer_instance

/-- The two equations for a counted pair determine `p` from `n` and `q`. -/
private def candidateP (n q : ℕ) : ℕ :=
  if n % 6 = 4 then n + q else n - (1 + n % 6) * q

/-- The candidate values of `q` are `3` and the integers between `7` and `6997`
congruent to `1` modulo `6` for which `q` and `q + 4` are prime. -/
private def candidateQs : List ℕ :=
  (3 :: List.range' 7 1166 6).filter (fun q => decide (q.Prime ∧ (q + 4).Prime))

private def hasCountedPair (n : ℕ) : Bool :=
  candidateQs.any (fun q => decide (Counted n (candidateP n q) q))

private theorem checkedInterval : (List.range' 50001 150).all hasCountedPair = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a218867_R1.H1 := by
  intro n hnUpper hnLower _
  have hn : n ∈ List.range' 50001 150 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hnChecked := List.all_eq_true.mp checkedInterval n hn
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hnChecked
  exact ⟨candidateP n q, q, of_decide_eq_true hq⟩
