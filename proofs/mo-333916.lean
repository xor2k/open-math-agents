import OMAStatements.S_mo_333916
open OMA.S_mo_333916

theorem OMA.solution : type_of% @OMA.S_mo_333916.main := by
  constructor
  · have hprime : Nat.Prime 3 := by decide
    rw [Polynomial.cyclotomic_prime]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    symm
    calc
      _ = Polynomial.X ^ 2 - Polynomial.C ((2 : ZMod 7) + 4) * Polynomial.X +
          Polynomial.C ((2 : ZMod 7) * 4) := by
        rw [Polynomial.C_add, Polynomial.C_mul]
        ring
      _ = _ := by
        rw [show (2 : ZMod 7) + 4 = -1 by decide, show (2 : ZMod 7) * 4 = 1 by decide]
        simp only [map_neg, map_one]
        ring
  · letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    rintro ⟨e, h⟩
    have he : (2 : ZMod 7) * e 1 = 4 * e 1 := by
      calc
        (2 : ZMod 7) * e 1 = e ((2 : ZMod 7) * 1) :=
          (e.map_smul (2 : ZMod 7) (1 : ZMod 7)).symm
        _ = 4 * e 1 := h 1
    have hn : e 1 ≠ 0 := by
      intro hz
      have h' : (1 : ZMod 7) = 0 := e.injective (hz.trans e.map_zero.symm)
      exact (by decide : (1 : ZMod 7) ≠ 0) h'
    exact (by decide : (2 : ZMod 7) ≠ 4) (mul_right_cancel₀ hn he)
