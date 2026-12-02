import OMAStatements.S_mo_419970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419970.main := by
  intro p k n hp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (n+1)
    exact ⟨q, hqp, hq, by simp [Nat.ModEq, Nat.mod_one]⟩
  · have := hp.pos
    obtain ⟨q, hq, hqn, hqm⟩ := Nat.exists_prime_gt_modEq_one (k := p ^ k) n (by positivity)
    exact ⟨q, hq, hqn, hqm⟩
