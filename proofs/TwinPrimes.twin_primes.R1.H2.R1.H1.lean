import OMAReductions.R_TwinPrimes_twin_primes_R1_H2_R1
import Mathlib

/-!
The divisor product and the local residue counts for the shifts zero and two
give the same sieve weights and singular series in both bounds.
-/

open Filter Finset Real

open scoped Topology BigOperators ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R1_H2_R1.H1 := by
  unfold OMA.R_TwinPrimes_twin_primes_R1_H2_R1.H1
  rintro ⟨r, hr, hr', l, k, hl, h⟩
  refine ⟨r, hr, hr', l, hl, 1 / ((k : ℝ) + 1), by positivity, ?_⟩
  dsimp only at h ⊢
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, hN, hbound⟩ := h M
  refine ⟨N, le_trans (le_max_left M 2) hN, ?_⟩
  have hprod (n : ℕ) : (∏ a ∈ ({0, 2} : Finset ℕ), (n + a)) = n * (n + 2) := by
    rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 2), Nat.add_zero]
  have hcard (p : Nat.Primes) :
      (({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card =
        if (p : ℕ) = 2 then 1 else 2 := by
    by_cases hp : (p : ℕ) = 2
    · simp [hp]
    · have hlt : 2 < (p : ℕ) := lt_of_le_of_ne p.property.two_le (Ne.symm hp)
      simp [hp, Nat.mod_eq_of_lt hlt]
  simp only [hprod, hcard, Nat.cast_ite, Nat.cast_one, Nat.cast_ofNat]
  refine hbound.trans_eq (Finset.sum_subset (Finset.filter_subset _ _) ?_)
  intro n hn hn'
  have hlarge : 2 < n := (le_trans (le_max_right M 2) hN).trans_lt (Finset.mem_Ioc.mp hn).1
  have heven : n % 2 ≠ 1 := fun hodd => hn' (Finset.mem_filter.mpr ⟨hn, hodd⟩)
  have hnprime : ¬n.Prime := fun hp => heven (hp.eq_two_or_odd.resolve_left (by omega))
  have hn2prime : ¬(n + 2).Prime := fun hp => heven (by
    have := hp.eq_two_or_odd.resolve_left (by omega)
    omega)
  simp [hnprime, hn2prime]
