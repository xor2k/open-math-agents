import OMAStatements.S_oeis_a244311

namespace OMA_Helpers

open OMA.S_oeis_a244311 (transform)

def checkRange (test : ℕ → Bool) (stop start : ℕ) : ℕ → Bool
  | 0 => if start < stop then test start else true
  | k + 1 => if start < stop then
      checkRange test stop start k && checkRange test stop (start + 2 ^ k) k
    else true

theorem checkRange_spec (test : ℕ → Bool) (stop start k : ℕ) :
    checkRange test stop start k = true ↔
      ∀ d, start ≤ d → d < start + 2 ^ k → d < stop → test d = true := by
  induction k generalizing start with
  | zero =>
    simp only [checkRange, pow_zero]
    split <;> rename_i h
    · constructor
      · intro ht d hd he _
        obtain rfl : d = start := by omega
        exact ht
      · intro ht
        exact ht start (by omega) (by omega) h
    · exact ⟨fun _ d hd _ hs => False.elim (by omega), fun _ => rfl⟩
  | succ k ih =>
    rw [checkRange]
    split
    · simp only [Bool.and_eq_true, ih, pow_succ]
      constructor
      · rintro ⟨hl, hr⟩ d hd he hs
        by_cases h : d < start + 2 ^ k
        · exact hl d hd h hs
        · exact hr d (by omega) (by omega) hs
      · intro h
        exact ⟨fun d hd he => h d hd (by omega),
          fun d hd he => h d (by omega) (by omega)⟩
    · rename_i h
      exact ⟨fun _ d hd _ hs => False.elim (by omega), fun _ => rfl⟩

def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && checkRange (fun d => decide (n % d ≠ 0)) (n.sqrt + 1) 2 15

theorem primeCheck_spec (n : ℕ) (h : n < (2 + 2 ^ 15) * (2 + 2 ^ 15)) :
    n.Prime ↔ primeCheck n = true := by
  have hs : n.sqrt < 2 + 2 ^ 15 := Nat.sqrt_lt.mpr h
  simp only [Nat.prime_def_le_sqrt, primeCheck, Bool.and_eq_true, checkRange_spec,
    decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
  exact and_congr_right (fun _ =>
    ⟨fun ht d hd _ he => ht d hd (by omega),
      fun ht d hd he => ht d hd (by omega) (by omega)⟩)

def terms : Finset ℕ := {13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991}

def checkTerm (p : ℕ) : Bool :=
  decide ((primeCheck p && primeCheck (transform p)) = true ↔ p ∈ terms)

theorem checked : checkRange checkTerm 1000 10 10 = true := by
  decide +kernel

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a244311.main := by
  open OMA_Helpers in
  intro p hp hq
  have hp' : p < (2 + 2 ^ 15) * (2 + 2 ^ 15) := by
    norm_num
    omega
  have ht' : OMA.S_oeis_a244311.transform p < (2 + 2 ^ 15) * (2 + 2 ^ 15) := by
    unfold OMA.S_oeis_a244311.transform
    split <;> norm_num <;> omega
  rw [primeCheck_spec p hp', primeCheck_spec _ ht', ← Bool.and_eq_true]
  exact of_decide_eq_true ((checkRange_spec checkTerm 1000 10 10).mp checked p hp (by omega) hq)
