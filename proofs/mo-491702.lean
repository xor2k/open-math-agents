import OMAStatements.S_mo_491702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491702.main := by
  have hsq24 : ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ^ 2 % 24 = 1 := by
    intro p hp hp5
    have h2 : ¬ 2 ∣ p := fun hd ↦ by
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd; omega
    have h3 : ¬ 3 ∣ p := fun hd ↦ by
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd; omega
    have hm2 : p % 2 = 1 := by omega
    have hm3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hmod8 : p ^ 2 % 8 = 1 := by
      have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      rw [Nat.pow_mod]
      rcases hr with h | h | h | h <;> rw [h]
    have hmod3 : p ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases hm3 with h | h <;> rw [h]
    omega
  refine ⟨hsq24, ?_, ?_, ?_⟩
  · intro s p hp
    have hsum : (∑ i : Fin s, p i ^ 2) ≡ (∑ _i : Fin s, 1) [MOD 24] :=
      Nat.ModEq.sum fun i _ ↦ by
        change p i ^ 2 % 24 = 1 % 24
        rw [hsq24 (p i) (hp i).1 (hp i).2]
    simpa [Nat.ModEq] using hsum
  · intro s k p hp
    have hsum : (∑ i : Fin s, p i ^ k) ≡ (∑ _i : Fin s, 1) [MOD 2] :=
      Nat.ModEq.sum fun i _ ↦ by
        have h2 : ¬ 2 ∣ p i := fun hd ↦ by
          have := (Nat.prime_dvd_prime_iff_eq (by decide) (hp i).1).mp hd
          have := (hp i).2; omega
        have hm : p i ≡ 1 [MOD 2] := by change p i % 2 = 1 % 2; omega
        simpa using hm.pow k
    simpa [Nat.ModEq] using hsum
  · intro s k hk p hp
    obtain ⟨m, rfl⟩ := hk
    have hsum : (∑ i : Fin s, p i ^ (2 * m)) ≡ (∑ _i : Fin s, 1) [MOD 3] :=
      Nat.ModEq.sum fun i _ ↦ by
        have h3 : ¬ 3 ∣ p i := fun hd ↦ by
          have := (Nat.prime_dvd_prime_iff_eq (by decide) (hp i).1).mp hd
          have := (hp i).2; omega
        have hsq3 : p i ^ 2 ≡ 1 [MOD 3] := by
          change p i ^ 2 % 3 = 1 % 3
          rw [Nat.pow_mod]
          have : p i % 3 = 1 ∨ p i % 3 = 2 := by omega
          rcases this with h | h <;> rw [h]
        rw [pow_mul]
        simpa using hsq3.pow m
    simpa [Nat.ModEq] using hsum
