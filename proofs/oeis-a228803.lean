import OMAStatements.S_oeis_a228803
import Mathlib

open OMA.S_oeis_a228803

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228803.main) := by
  classical
  rintro ⟨hrange, hmono⟩
  have hpos {d : ℕ} (hd : IsDenominator d) : 0 < d := by
    obtain ⟨l, _, _, rfl⟩ := hd
    exact Rat.den_pos _
  have hone : IsDenominator 1 := by
    refine ⟨[1], by simp, ?_, ?_⟩
    · simp
    · simp [continuedFraction]
  have hinf : Set.Infinite {d : ℕ | IsDenominator d} := by
    rw [← hrange]
    exact Set.infinite_range_of_injective hmono.injective
  obtain ⟨n, hn⟩ : 1 ∈ Set.range a := hrange.symm ▸ hone
  have hlt : Nat.nth IsDenominator 0 < Nat.nth IsDenominator (n + 1) := by
    exact Nat.nth_strictMono hinf (Nat.zero_lt_succ n)
  have hfirst : IsDenominator (Nat.nth IsDenominator 0) := by
    exact Nat.nth_mem_of_infinite hinf _
  change Nat.nth IsDenominator (n + 1) = 1 at hn
  rw [hn] at hlt
  have := hpos hfirst
  omega
