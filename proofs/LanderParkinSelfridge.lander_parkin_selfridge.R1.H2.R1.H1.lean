import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1
import Mathlib

/-!
Order the two tuples by length. A common prime factor can be removed from every term
while preserving the power-sum equality and decreasing the sum of the left tuple.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1
  intro primitive k n m x y hk hn hm hx hy hxy hsum
  by_contra hbound
  have ordered (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hlt : a + b < k)
      (u : Fin a → ℕ) (v : Fin b → ℕ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
      (huv : ∀ i j, u i ≠ v j) : (∑ i, u i ^ k) ≠ ∑ j, v j ^ k := by
    have descend (total : ℕ) :
        ∀ (s : Fin a → ℕ) (t : Fin b → ℕ), (∑ i, s i) = total →
          (∀ i, 0 < s i) → (∀ j, 0 < t j) → (∀ i j, s i ≠ t j) →
          (∑ i, s i ^ k) ≠ ∑ j, t j ^ k := by
      induction total using Nat.strong_induction_on with
      | h total ih =>
        intro s t htotal hs ht hst heq
        by_cases hprimitive :
            ∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ s i) ∨ (∃ j, ¬ p ∣ t j)
        · exact primitive k a b s t hk ha hab hlt hs ht hst hprimitive heq
        · push Not at hprimitive
          obtain ⟨p, hp, hps, hpt⟩ := hprimitive
          choose s' hsf using hps
          choose t' htf using hpt
          have hs' (i : Fin a) : 0 < s' i := by
            apply Nat.pos_of_ne_zero
            intro hz
            simpa [hsf i, hz] using hs i
          have ht' (j : Fin b) : 0 < t' j := by
            apply Nat.pos_of_ne_zero
            intro hz
            simpa [htf j, hz] using ht j
          have hst' (i : Fin a) (j : Fin b) : s' i ≠ t' j := by
            intro hij
            exact hst i j (by rw [hsf i, htf j, hij])
          have hsmall : (∑ i, s' i) < total := by
            rw [← htotal]
            apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, ha⟩, Finset.mem_univ _⟩
            intro i _
            rw [hsf i]
            simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (hs' i)
          simp only [hsf, htf, mul_pow, ← Finset.mul_sum] at heq
          exact ih _ hsmall s' t' rfl hs' ht' hst'
            (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) heq)
    exact descend _ u v rfl hu hv huv
  rcases le_total n m with hnm | hmn
  · exact ordered n m hn hnm (by omega) x y hx hy hxy hsum
  · exact ordered m n hm hmn (by omega) y x hy hx (fun j i => (hxy i j).symm) hsum.symm
