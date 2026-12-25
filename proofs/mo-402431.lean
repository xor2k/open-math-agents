import OMAStatements.S_mo_402431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402431.main := by
  intro l q hl hq hc
  have key : ∀ i : ℕ, l ∣ q ^ i - 1 ↔ orderOf (q : ZMod l) ∣ i := by
    intro i
    have h1 : 1 ≤ q ^ i := Nat.one_le_pow _ _ hq
    rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, sub_eq_zero]
    push_cast
    exact Iff.rfl
  refine ⟨fun i => ?_, key⟩
  have hd : l ∣ q ^ Nat.totient l - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq)).1 (Nat.ModEq.pow_totient hc).symm
  obtain ⟨k, hk⟩ := hd
  have h1 : 1 ≤ q ^ i := Nat.one_le_pow _ _ hq
  have h2 : 1 ≤ q ^ Nat.totient l := Nat.one_le_pow _ _ hq
  have h3 : q ^ (i + Nat.totient l) - 1 = (q ^ i - 1) + l * (q ^ i * k) := by
    have h4 : q ^ Nat.totient l = l * k + 1 := by omega
    have h5 : q ^ (i + Nat.totient l) = q ^ i + l * (q ^ i * k) := by
      rw [pow_add, h4]; ring
    omega
  rw [h3]
  simp
