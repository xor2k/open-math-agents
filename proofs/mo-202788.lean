import OMAStatements.S_mo_202788
import Mathlib

private theorem kernelZero {F : Type} [Field F] [Fintype F] [CharP F 2] {q : ℕ}
    (hcard : Fintype.card F = 2 ^ q) (hq : ¬ 3 ∣ q) {x : F}
    (hx : x ^ 4 + x ^ 2 + x = 0) : x = 0 := by
  -- Squaring the kernel equation and cancelling the common terms gives x⁸ = x.
  have hs := congrArg (fun t : F => t ^ 2) hx
  change (x ^ 4 + x ^ 2 + x) ^ 2 = (0 : F) ^ 2 at hs
  rw [add_pow_char _ _ 2, add_pow_char _ _ 2, ← pow_mul, ← pow_mul,
    zero_pow (by decide : 2 ≠ 0)] at hs
  have height : x ^ 8 = x := by
    apply add_right_cancel (b := x ^ 4 + x ^ 2)
    rw [← add_assoc, hs, add_comm x, hx]
  have hthree : Function.IsPeriodicPt (frobenius F 2) 3 x := by
    change (frobenius F 2)^[3] x = x
    rw [iterate_frobenius]
    exact height
  have hfield : Function.IsPeriodicPt (frobenius F 2) q x := by
    change (frobenius F 2)^[q] x = x
    rw [iterate_frobenius, ← hcard]
    exact FiniteField.pow_card x
  have hfixed := hthree.gcd hfield
  rw [show Nat.gcd 3 q = 1 from Nat.prime_three.coprime_iff_not_dvd.mpr hq] at hfixed
  have hsq : x ^ 2 = x := by
    change (frobenius F 2)^[1] x = x at hfixed
    simpa only [iterate_frobenius, pow_one] using hfixed
  have hfour : x ^ 4 = x := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := pow_mul x 2 2
      _ = x := by rw [hsq, hsq]
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rwa [hfour, hsq, ← two_mul, htwo, zero_mul, zero_add] at hx

theorem OMA.solution : type_of% @OMA.S_mo_202788.main := by
  intro F _ _ q hcard
  have hq : q ≠ 0 := by
    intro h
    subst q
    simp at hcard
    exact (ne_of_gt Fintype.one_lt_card) hcard
  have hchar : ringChar F = 2 := by
    apply (FiniteField.even_card_iff_char_two (F := F)).2
    rw [← Nat.even_iff, hcard]
    exact Nat.even_pow.2 ⟨by decide, hq⟩
  have : CharP F 2 := ringChar.of_eq hchar
  have hadd (x y : F) : (x + y) ^ 4 + (x + y) ^ 2 + (x + y) =
      (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y) := by
    have hfour : (x + y) ^ 4 = x ^ 4 + y ^ 4 := add_pow_char_pow x y 2 2
    rw [hfour, add_pow_char x y 2]
    ring
  refine ⟨hadd, fun hdiv => Finite.injective_iff_bijective.mp ?_⟩
  let f : F →+ F := AddMonoidHom.mk' (fun x => x ^ 4 + x ^ 2 + x) hadd
  change Function.Injective f
  exact (injective_iff_map_eq_zero f).2 fun x hx => kernelZero hcard hdiv hx
