import OMAStatements.S_mo_102658
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_102658

theorem forest_bound (D : Nat) (hD : 0 < D) {m a k : Nat} (h : Forest D m a k) :
    k ≤ a * D ^ m := by
  induction h with
  | empty m => simp
  | leaf m δ hδ => exact Nat.mul_pos hδ (Nat.pow_pos hD)
  | split _ _ ih1 ih2 => rw [add_mul]; omega
  | @cut m a b k hb _ ih =>
    calc k ≤ b * D ^ m := ih
      _ ≤ (a * D) * D ^ m := Nat.mul_le_mul_right _ hb
      _ = a * D ^ (m + 1) := by ring

theorem total_bound (f : Nat → Nat) (B : Nat) :
    ∀ n, (∀ i, i < n → f i ≤ B) → total f n ≤ n * B := by
  intro n
  induction n with
  | zero => intro _; simp [total]
  | succ n ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [total]
    rw [add_mul, one_mul]; omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_102658.main := by
  intro N q R n c f hn hc hf
  have hb : ∀ i, i < n → f i ≤ (R+1) ^ (q*(N-q)) := by
    intro i hi
    have := OMA_Helpers.forest_bound (R+1) (by omega) (hf i hi)
    simpa using this
  have ht := OMA_Helpers.total_bound f _ n hb
  calc c ≤ OMA.S_mo_102658.total f n := hc
    _ ≤ n * (R+1) ^ (q*(N-q)) := ht
    _ ≤ 2^N * (R+1) ^ (q*(N-q)) := Nat.mul_le_mul_right _ hn
