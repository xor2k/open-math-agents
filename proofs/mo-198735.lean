import OMAStatements.S_mo_198735
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace OMA.P_mo_198735

noncomputable section

universe u

private abbrev orderVal : AddValuation (HahnSeries ℚ (ULift.{u} ℚ)) (WithTop ℚ) :=
  HahnSeries.addVal ℚ (ULift.{u} ℚ)

private abbrev V := orderVal.{u}.toValuation.valuationSubring

-- adapted from `monomial` in proofs/mo-260823.lean
private def monomial (r : ℚ) (hr : 0 ≤ r) : V.{u} :=
  ⟨HahnSeries.single r 1, by
    change (0 : WithTop ℚ) ≤ orderVal (HahnSeries.single r 1)
    rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]
    exact_mod_cast hr⟩

private theorem monomial_mem_maximalIdeal (r : ℚ) (hr : 0 < r) :
    monomial r hr.le ∈ IsLocalRing.maximalIdeal V.{u} := by
  rw [Valuation.mem_maximalIdeal_iff]
  change (0 : WithTop ℚ) < orderVal (HahnSeries.single r 1)
  rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]
  exact_mod_cast hr

/-- The monomial of exponent one belongs to every maximal-ideal power. -/
private theorem monomial_mem_pow (n : ℕ) :
    monomial 1 zero_le_one ∈ IsLocalRing.maximalIdeal V.{u} ^ n := by
  by_cases hn : n = 0
  · simp [hn]
  have hnq : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hr : (0 : ℚ) < 1 / n := div_pos zero_lt_one hnq
  have heq : monomial (1 / n) hr.le ^ n = monomial 1 zero_le_one := by
    apply Subtype.ext
    change (HahnSeries.single (1 / (n : ℚ)) (1 : ULift.{u} ℚ)) ^ n = HahnSeries.single 1 1
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hnq.ne']
  exact heq ▸ Ideal.pow_mem_pow (monomial_mem_maximalIdeal _ hr) n

private theorem monomial_ne_zero : monomial.{u} 1 zero_le_one ≠ 0 := by
  intro h
  have hc := congrArg (fun x : V.{u} => x.val.coeff 1) h
  simp [monomial] at hc

private theorem monomial_maps_to_zero :
    AdicCompletion.of (IsLocalRing.maximalIdeal V.{u}) V.{u} (monomial 1 zero_le_one) = 0 := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [AdicCompletion.evalₐ_of, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (monomial_mem_pow n)

private theorem not_noetherian : ¬ IsNoetherianRing V.{u} := by
  intro h
  exact monomial_ne_zero
    (AdicCompletion.of_injective (IsLocalRing.maximalIdeal V.{u}) V.{u}
      (monomial_maps_to_zero.trans (map_zero _).symm))

end

end OMA.P_mo_198735

open OMA.P_mo_198735 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198735.main) := by
  intro h
  have hf := h V not_noetherian
  exact monomial_ne_zero (hf.injective (monomial_maps_to_zero.trans (map_zero _).symm))
