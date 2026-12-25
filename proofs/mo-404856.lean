import OMAStatements.S_mo_404856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404856.main := by
  intro p hp hp2
  have hpp : p.Prime := hp.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 hd)
  have hψ : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  refine ⟨?_, ?_⟩
  · intro a r ha
    have hconj : ∀ b : ZMod p,
        (starRingEnd ℂ) (ZMod.stdAddChar b) = ZMod.stdAddChar (-b) := by
      intro b
      exact (AddChar.map_neg_eq_conj _ b).symm
    have step : ∀ y : ZMod p,
        ∑ x : ZMod p, ZMod.stdAddChar ((a * x ^ 2 + r * x) + -(a * y ^ 2 + r * y))
          = ∑ h : ZMod p, ZMod.stdAddChar (a * h ^ 2 + r * h) *
              ZMod.stdAddChar (y * (2 * a * h)) := by
      intro y
      rw [← Equiv.sum_comp (Equiv.addRight y)]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [Equiv.coe_addRight]
      ring
    have key : (∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 2 + r * x)) *
        (starRingEnd ℂ) (∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 2 + r * x)) = (p : ℂ) := by
      rw [map_sum, Finset.sum_mul_sum]
      simp_rw [hconj, ← AddChar.map_add_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [step]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ]
      simp [h2, ha, ZMod.card]
    have hn : (((‖∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 2 + r * x)‖ ^ 2 : ℝ)) : ℂ)
        = (p : ℂ) := by
      rw [← key, Complex.mul_conj, Complex.sq_norm]
    exact_mod_cast hn
  · have term : ∀ x d : ZMod p,
        ZMod.stdAddChar (x ^ 2) * ZMod.stdAddChar (-3 * (x + d) ^ 2) *
          ZMod.stdAddChar (3 * (x + 2 * d) ^ 2) * ZMod.stdAddChar (-(x + 3 * d) ^ 2)
          = (1 : ℂ) := by
      intro x d
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      have e : x ^ 2 + -3 * (x + d) ^ 2 + 3 * (x + 2 * d) ^ 2 + -(x + 3 * d) ^ 2 = 0 := by
        ring
      rw [e, AddChar.map_zero_eq_one]
    simp only [term, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    ring
