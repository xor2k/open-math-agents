import OMAReductions.R_mse_1838931_R2
import Mathlib

/-! Wilson's theorem gives `24 * (p-5)! ≡ -1 (mod p)`; with `24 q ≡ -1` and `24` invertible
mod `p`, we get `(p-5)! ≡ q`. -/

theorem OMA.solution : OMA.R_mse_1838931_R2.H1 := by
  unfold OMA.R_mse_1838931_R2.H1
  rintro p hp h7 ⟨q, hq, hqp, hdvd⟩
  refine ⟨q, p - 5, hq, hqp, by omega, by omega, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 5 := ⟨p - 5, by omega⟩
  have hn : n + 5 - 5 = n := by omega
  rw [hn]
  have : Fact (n + 5).Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have hw := ZMod.wilsons_lemma (p := n + 5)
  have e : n + 5 - 1 = n + 4 := by omega
  rw [e] at hw
  have hz : ((n + 5 : ℕ) : ZMod (n + 5)) = 0 := ZMod.natCast_self _
  push_cast at hz
  have h4 : ((n + 4).factorial : ZMod (n + 5)) = n.factorial * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hn1 : ((n : ZMod (n + 5))) = -5 := by linear_combination hz
  rw [h4, hn1] at hw
  have hq0 : ((24 * q + 1 : ℕ) : ZMod (n + 5)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hq0
  have h24 : (24 : ZMod (n + 5)) ≠ 0 := by
    intro h
    have : ((24 : ℕ) : ZMod (n + 5)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have hd : n + 5 ∣ 24 := this
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hn19 : n ≤ 19 := by omega
    interval_cases n <;> first | omega | (norm_num at hd)
  apply mul_left_cancel₀ h24
  linear_combination hq0 - hw
