import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1
import Mathlib

/-! The auxiliary hypotheses in the reduction follow from centerlessness, even order,
and conjugacy to coprime powers. -/

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  classical
  intro classify G _ _ _ hDistinct hRational hCenter hEven
  have hOddPrime : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
    rcases (Nat.card G).eq_two_pow_or_exists_odd_prime_and_dvd with hPower | ⟨p, hp, hd, ho⟩
    · obtain ⟨k, hk⟩ := hPower
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hCenterLt : ⊥ < Subgroup.center G := (IsPGroup.of_card hk).bot_lt_center
      exact False.elim ((ne_of_gt hCenterLt) hCenter)
    · exact ⟨p, hp, ho, hd⟩
  have hCard : 6 ≤ Nat.card G := by
    obtain ⟨p, hp, ho, hd⟩ := hOddPrime
    obtain ⟨k, hk⟩ := hEven
    have hkPos : 0 < k := by
      have := Nat.card_pos (α := G)
      omega
    have hpGe : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨j, hj⟩ := ho
      omega
    have hMul : p ∣ 2 * k := by
      rwa [two_mul, ← hk]
    have hpNotDvd : ¬ p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have hkGe := Nat.le_of_dvd hkPos ((hp.dvd_mul.mp hMul).resolve_left hpNotDvd)
    omega
  have hNoncomm : ∃ g h : G, g * h ≠ h * g := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    refine ⟨g, ?_⟩
    by_contra! hComm
    have hMem : g ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun h => (hComm h).symm
    rw [hCenter, Subgroup.mem_bot] at hMem
    exact hg hMem
  have hInverse : ∀ x : G, IsConj x x⁻¹ := by
    intro x
    have hSucc : Nat.card G - 1 + 1 = Nat.card G := by omega
    have hCoprime : (Nat.card G - 1 + 1).Coprime (Nat.card G - 1) := by simp
    rw [hSucc] at hCoprime
    have hPow : x ^ (Nat.card G - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, hSucc, pow_card_eq_one']
    simpa only [hPow] using hRational x (Nat.card G - 1) hCoprime
  exact classify G hDistinct hRational hCenter hEven hCard hOddPrime hNoncomm hInverse
