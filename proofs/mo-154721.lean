import OMAStatements.S_mo_154721
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_154721.main := by
  intro p _ r hr f hf hev
  have hp := (Fact.out : p.Prime).two_le
  by_contra hne
  have hlt : f.natDegree < p - 1 := by omega
  have hq : (X + C (1 : ZMod p)).natDegree = 1 := natDegree_X_add_C 1
  set g := f.comp (X + C 1) - C r * f with hg
  have hgd : g.natDegree ≤ f.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_C_mul_le _ _))
    rw [natDegree_comp, hq, mul_one]
  have hg0 : g = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' g (Finset.univ.erase (-1))
    · intro x hx
      have hx' : x ≠ -1 := Finset.ne_of_mem_erase hx
      have hv : (x + 1).val = x.val + 1 := by
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        have hxl : x.val < p := ZMod.val_lt x
        have hxne : x.val ≠ p - 1 := by
          intro h
          apply hx'
          have : x = ((p - 1 : ℕ) : ZMod p) := by rw [← h, ZMod.natCast_zmod_val]
          rw [this, Nat.cast_sub (by omega)]; simp
        rw [ZMod.val_add_of_lt (by omega), h1]
      simp [hg, eval_comp, hev, hv, pow_succ, mul_comm]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  have hc := congrArg (fun q => q.coeff f.natDegree) hg0
  simp only [hg, coeff_sub, coeff_C_mul, coeff_zero] at hc
  have hcomp : (f.comp (X + C 1)).coeff f.natDegree = f.leadingCoeff := by
    have := leadingCoeff_comp (p := f) (q := X + C (1 : ZMod p)) (by rw [hq]; norm_num)
    rw [leadingCoeff, natDegree_comp, hq, mul_one] at this
    rw [this, leadingCoeff_X_add_C, one_pow, mul_one]
  rw [hcomp, ← leadingCoeff] at hc
  have : (1 - r) * f.leadingCoeff = 0 := by rw [sub_mul, one_mul]; exact hc
  rcases mul_eq_zero.mp this with h | h
  · exact hr (sub_eq_zero.mp h).symm
  · rw [leadingCoeff_eq_zero] at h
    have := hev 0
    simp [h] at this
