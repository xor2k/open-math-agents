import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1
import Mathlib

theorem OMA.solution : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H1 := by
  intro ⟨f, hf, solve⟩
  refine ⟨f, hf, ?_⟩
  intro p g h hp hgp hhp horder hh
  have hhpos : 1 ≤ h := by
    by_contra! hsmall
    have hz : h = 0 := by omega
    exact hh (by simp [hz])
  rcases hp.eq_two_or_odd' with rfl | hpodd
  · have hg₁ : (g : ZMod 2) = 1 := orderOf_eq_one_iff.mp horder
    have hh₁ : h = 1 := by omega
    simp [hg₁, hh₁]
  · have hpgt : 2 < p := by
      have hpmin := hp.two_le
      obtain ⟨k, hk⟩ := hpodd
      omega
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    have hgmin : 2 ≤ g := by
      by_contra! hsmall
      have hcases : g = 0 ∨ g = 1 := by omega
      rcases hcases with rfl | rfl
      · simp only [Nat.cast_zero, orderOf_zero] at horder
        omega
      · simp only [Nat.cast_one, orderOf_one] at horder
        omega
    have hlucas : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p] := by
      intro q hq hqdvd hcongr
      have hp₁ : 0 < p - 1 := by omega
      have hpos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd hp₁ hqdvd) hq.pos
      have hlt : (p - 1) / q < orderOf (g : ZMod p) := by
        rw [horder]
        exact Nat.div_lt_self hp₁ hq.one_lt
      have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcongr
      push_cast at heq
      exact pow_ne_one_of_lt_orderOf hpos.ne' hlt heq
    have hcongr := solve p g h hp hpodd hgmin hgp hhpos hhp hlucas
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcongr
