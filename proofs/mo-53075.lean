import OMAStatements.S_mo_53075

open OMA.S_mo_53075
open scoped BigOperators NumberField

namespace Mo53075Counterexample

abbrev L := CyclotomicField 3 ℚ

lemma ratCyclotomicTwo : IsCyclotomicExtension ({2} : Set ℕ) ℚ ℚ := by
  apply (IsCyclotomicExtension.iff_singleton 2 ℚ ℚ).2
  refine ⟨⟨-1, IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide)⟩, ?_⟩
  intro x
  simpa only [Algebra.algebraMap_self_apply] using
    (Algebra.adjoin ℚ {b : ℚ | b ^ 2 = 1}).algebraMap_mem x

lemma zmodThreeCases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = -1 := by
  have hlt : x.val < 3 := ZMod.val_lt x
  have hv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
  rcases hv with h | h | h
  · exact Or.inl (ZMod.val_injective 3 (h.trans (by rfl)))
  · exact Or.inr (Or.inl (ZMod.val_injective 3 (h.trans (by rfl))))
  · exact Or.inr (Or.inr (ZMod.val_injective 3 (h.trans (by rfl))))

lemma zmodThreeNegOne : (-1 : ZMod 3) ≠ 1 := by decide

lemma zmodThreeTwo : (2 : ZMod 3) ≠ 0 := by decide

lemma zmodThreeSub : (-1 - 1 : ZMod 3) ≠ 0 := by decide

end Mo53075Counterexample

open Mo53075Counterexample

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53075.main) := by
  intro h
  have hp : Nat.Prime 3 := by decide
  letI : Fact (Nat.Prime 3) := ⟨hp⟩
  have hcyclo : IsCyclotomicExtension ({3} : Set ℕ) ℚ (CyclotomicField 3 ℚ) := by
    exact CyclotomicField.isCyclotomicExtension 3 ℚ
  obtain ⟨ζ, hζ⟩ := ((IsCyclotomicExtension.iff_singleton 3 ℚ L).mp hcyclo).1
  let red : (𝓞 ℚ) →+* ZMod 3 :=
    (Int.castRingHom (ZMod 3)).comp Rat.ringOfIntegersEquiv.toRingHom
  have hred : Function.Surjective red :=
    (ZMod.intCast_surjective (n := 3)).comp Rat.ringOfIntegersEquiv.surjective
  let P : Ideal (𝓞 ℚ) := RingHom.ker red
  have hP : P.IsPrime := RingHom.ker_isPrime red
  have hpP : ((3 : ℕ) : 𝓞 ℚ) ∈ P := by
    change ((3 : ℕ) : 𝓞 ℚ) ∈ RingHom.ker red
    apply RingHom.mem_ker.mpr
    simpa only [map_natCast] using ZMod.natCast_self 3
  have hker_le : RingHom.ker (algebraMap (𝓞 ℚ) (𝓞 L)) ≤ P := by
    rw [NumberField.RingOfIntegers.ker_algebraMap_eq_bot ℚ L]
    exact bot_le
  have hex : ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧
      Q.comap (algebraMap (𝓞 ℚ) (𝓞 L)) = P :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P hker_le
  obtain ⟨Q, hQ, hQP⟩ := hex
  have hr : orderOf (3 : ZMod 2) = 1 :=
    orderOf_eq_one_iff.mpr (by decide)
  let χ : ZMod 3 → 𝓞 ℚ := fun x => if x = 1 then 1 else -1
  have hχ : ∀ x ≠ 0, χ x ^ 2 = 1 ∧
      red (χ x) = x ^ ((3 ^ orderOf (3 : ZMod 2) - 1) / 2) := by
    intro x hx
    rw [hr]
    change χ x ^ 2 = 1 ∧ red (χ x) = x ^ (1 : ℕ)
    rcases zmodThreeCases x with h0 | h1 | hn
    · exact (hx h0).elim
    · simp [χ, h1]
    · simp [χ, hn, zmodThreeNegOne, pow_two]
  have hh := @h 2 3 (by decide) hp (by decide) ℚ L
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance ratCyclotomicTwo hcyclo
    ζ hζ P hP hpP Q hQ hQP
    (ZMod 3) inferInstance inferInstance (Algebra.id (ZMod 3)) red hred rfl χ hχ 0
  let z : 𝓞 L := hζ.toInteger
  have hz : IsPrimitiveRoot z 3 := hζ.toInteger_isPrimitiveRoot
  have hzsum : z + z ^ 2 = -1 := by
    have hprod : (z - 1) * (z + z ^ 2 + 1) = 0 := by
      calc
        _ = z ^ 3 - 1 := by ring
        _ = 0 := by rw [hz.pow_eq_one, sub_self]
    have hzero : z + z ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left
        (IsPrimitiveRoot.sub_one_ne_zero (by decide : 1 < 3) hz)
    calc
      z + z ^ 2 = (z + z ^ 2 + 1) - 1 := by ring
      _ = -1 := by rw [hzero, zero_sub]
  letI : DecidableEq (ZMod 3) := Classical.decEq (ZMod 3)
  have hsum : (∑ x : ZMod 3, if x = 0 then 0 else z ^ x.val) = -1 := by
    let f : ZMod 3 → 𝓞 L := fun x => if x = 0 then 0 else z ^ x.val
    change (∑ x : Fin 3, f x) = -1
    rw [Fin.sum_univ_three]
    change f (0 : ZMod 3) + f (1 : ZMod 3) + f (2 : ZMod 3) = -1
    have h1 : (1 : ZMod 3) ≠ 0 := one_ne_zero
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    simpa only [f, if_pos (rfl : (0 : ZMod 3) = 0), if_neg h1, if_neg zmodThreeTwo,
      hv1, hv2, pow_one, zero_add] using hzsum
  have hdigit (i : ℕ) : digit 2 3 0 i = 0 := by simp [digit]
  have hexp : ((-(0 : ℤ)) % ((2 : ℕ) : ℤ)).toNat = 0 := rfl
  have hmem : (∑ x : ZMod 3, if x = 0 then 0 else z ^ x.val) - 1 ∈ Q := by
    simpa only [hdigit, hexp, Nat.factorial_zero, Finset.prod_const_one,
      Finset.sum_const_zero, Nat.cast_one, pow_zero, map_one, one_mul,
      Nat.zero_add, pow_one, Algebra.trace_self_apply, z] using hh
  rw [hsum] at hmem
  have hbad : (-1 - 1 : 𝓞 ℚ) ∈ P := by
    rw [← hQP]
    change algebraMap (𝓞 ℚ) (𝓞 L) (-1 - 1) ∈ Q
    simpa only [map_sub, map_neg, map_one] using hmem
  have hredbad : red (-1 - 1) = 0 := RingHom.mem_ker.mp hbad
  apply zmodThreeSub
  simpa only [map_sub, map_neg, map_one] using hredbad
