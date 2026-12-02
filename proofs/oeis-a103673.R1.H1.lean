import OMAReductions.R_oeis_a103673_R1
import Mathlib

namespace OMA.R_oeis_a103673_R1

open OMA.S_oeis_a103673

/-- A remainder of 120 modulo 128 gives the seven low bits of the target block. -/
private theorem window_infix {x : ℕ} (h : x % 128 = 120) :
    (Nat.digits 2 120).IsInfix (Nat.digits 2 x) := by
  have hlen : 2 ^ (Nat.digits 2 120).length = 128 := by decide +kernel
  have hx : x = 120 + 2 ^ (Nat.digits 2 120).length * (x / 128) := by
    rw [hlen, ← h]
    exact (Nat.mod_add_div x 128).symm
  conv_rhs => rw [hx, ← Nat.digits_append_digits (by decide : 0 < 2)]
  exact (List.prefix_append _ _).isInfix

/-- Scan the specified number of seven-bit windows, starting at the low end. -/
private def scan : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x => x % 128 == 120 || scan fuel (x / 2)

private theorem scan_sound {fuel x : ℕ} (h : scan fuel x = true) :
    (Nat.digits 2 120).IsInfix (Nat.digits 2 x) := by
  induction fuel generalizing x with
  | zero => simp [scan] at h
  | succ fuel ih =>
    simp only [scan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact window_infix h
    · by_cases hx : x = 0
      · simpa [hx] using ih h
      · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hx]
        exact List.infix_cons (ih h)

private def checkBlock (block : ℕ) : Bool :=
  (List.range' (66 + 55 * block) 55).all (fun n => scan 1600 n.factorial)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem blocks_checked (block : ℕ) (hblock : block < 17) :
    checkBlock block = true := by
  interval_cases block <;> decide +kernel

end OMA.R_oeis_a103673_R1

open OMA.R_oeis_a103673_R1 in
theorem OMA.solution : OMA.R_oeis_a103673_R1.H1 := by
  intro n hn hupper
  let block := (n - 66) / 55
  have hblock : block < 17 := by omega
  have hmem : n ∈ List.range' (66 + 55 * block) 55 := by
    rw [List.mem_range'_1]
    constructor <;> omega
  exact if_pos (scan_sound (List.all_eq_true.mp (blocks_checked block hblock) n hmem))
