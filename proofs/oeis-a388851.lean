import OMAStatements.S_oeis_a388851
import Mathlib

namespace OMA_Helpers

lemma key (a c z : ℕ) (ha : 0 < a) (hc : a + 1 < c) (hz : a.factorial * c = z ^ 2) :
    OMA.S_oeis_a388851.contains c := by
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
  refine ⟨a, b, z * b.factorial, ha, by omega, by omega, ?_⟩
  rw [Nat.factorial_succ, mul_pow, ← hz]
  ring

lemma key2 (a m z : ℕ) (ha : 0 < a) (hm : a < m)
    (hz : a.factorial * ((m + 1) * (m + 2)) = z ^ 2) :
    OMA.S_oeis_a388851.contains (m + 2) := by
  refine ⟨a, m, z * m.factorial, ha, hm, by omega, ?_⟩
  rw [Nat.factorial_succ, Nat.factorial_succ, mul_pow, ← hz]
  ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a388851.main := by
  constructor
  · intro a n ha h
    have hmem : OMA.S_oeis_a388851.kernelFactor a ∈
        {m | 0 < m ∧ ∃ z : ℕ, a.factorial * m = z ^ 2} :=
      Nat.sInf_mem ⟨a.factorial, Nat.factorial_pos a, a.factorial, by rw [sq]⟩
    obtain ⟨_, z, hz⟩ := hmem
    exact OMA_Helpers.key a _ (z * n) ha h (by rw [mul_pow, ← hz]; ring)
  · intro a u v x y ha huv hxy h
    obtain ⟨m, hm⟩ : ∃ m, v * y ^ 2 = m + 1 := ⟨v * y ^ 2 - 1, by omega⟩
    have e : v * y ^ 2 + 1 = m + 2 := by omega
    have e2 : u * x ^ 2 = m + 2 := by omega
    rw [e]
    refine OMA_Helpers.key2 a m (u * v * y * x) ha (by omega) ?_
    rw [huv, ← hm, ← e2]
    ring
