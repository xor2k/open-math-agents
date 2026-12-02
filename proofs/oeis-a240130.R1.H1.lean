import OMAReductions.R_oeis_a240130_R1
import Mathlib

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt - 1)).all (fun d => n % d != 0)

private theorem trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  exact and_congr_right (fun _ => by
    constructor
    · intro h d hd hs
      exact h d ⟨hd, by omega⟩
    · intro h d hd
      exact h d hd.1 (by omega))

-- Every prime up to 500 has a witness among 0 through 28.
set_option maxRecDepth 4096 in
private theorem bounded :
    ((List.range 501).all fun p =>
      !trialPrime p || (List.range 29).any (fun k => trialPrime (p ^ 2 + k ^ 2))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a240130_R1.H1 := by
  intro p hp hle
  have h := List.all_eq_true.mp bounded p (List.mem_range.mpr (Nat.lt_succ_of_le hle))
  rw [(trialPrime_iff p).mpr hp, Bool.not_true, Bool.false_or] at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  exact ⟨k, (trialPrime_iff _).mp hk⟩
