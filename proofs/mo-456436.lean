import OMAStatements.S_mo_456436
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory
open OMA.S_mo_456436

namespace OMA.P_mo_456436

universe u

private abbrev R := PowerSeries (ULift.{u} (ZMod 2))

private lemma completeIntersection : IsCompleteIntersection R := by
  let : IsAdicComplete (IsLocalRing.maximalIdeal R) R := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  let e := (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal R)).toRingEquiv
  exact ⟨R, inferInstance, inferInstance, e.toRingHom, [], e.surjective,
    RingTheory.Sequence.IsRegular.nil R R, by simp⟩

private noncomputable def torZeroIso {A : Type*} [CommRing A]
    (M N : ModuleCat A) : tor 0 M N ≅ M ⊗ N :=
  ((tensorLeft M).leftDerivedZeroIsoSelf).app N

private theorem counterexample : ¬ (type_of% @OMA.S_mo_456436.main.{u}) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP R.{u} 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
  let m := IsLocalRing.maximalIdeal R.{u}
  let M := ModuleCat.of R.{u} R.{u}
  let N := ModuleCat.of R.{u} (R.{u} ⧸ m)
  have hdim : ringKrullDim R.{u} = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R.{u}
  have hM : moduleDim M = 1 := by
    change ringKrullDim (R ⧸ Module.annihilator R R) = 1
    rw [Module.annihilator_eq_bot.mpr inferInstance,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R), hdim]
  have hN : moduleDim N = 0 := by
    change ringKrullDim (R ⧸ Module.annihilator R (R ⧸ m)) = 0
    rw [Ideal.annihilator_quotient]
    let : Field (R ⧸ m) := Ideal.Quotient.field m
    exact ringKrullDim_eq_zero_of_field _
  have : IsSimpleModule R N :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal R))
  have hlen : Module.length R N = 1 := Module.length_eq_one R N
  have htensor : Module.length R (TensorProduct R M N) < ⊤ := by
    rw [(TensorProduct.lid R N).length_eq, hlen]
    exact ENat.natCast_lt_top 1
  let eF : frobeniusModule 2 M ≅ M :=
    (Functor.Monoidal.εIso (ModuleCat.extendScalars (frobenius R 2))).symm
  let e : tor 0 M N ≅ N := torZeroIso M N ≪≫ λ_ N
  let e' : tor 0 (frobeniusModule 2 M) N ≅ N :=
    torZeroIso (frobeniusModule 2 M) N ≪≫ tensorIso eF (Iso.refl N) ≪≫ λ_ N
  have hle := h R.{u} 2 completeIntersection 1 (by simpa using hdim) M N htensor
    (by simp [hM, hN]) 0
  rw [e.toLinearEquiv.length_eq, e'.toLinearEquiv.length_eq, hlen] at hle
  norm_num at hle

end OMA.P_mo_456436

/-- Over the DVR of power series over `ZMod 2`, the free module of rank one and the
residue field have degree-zero Tor of length one, even after Frobenius base change. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456436.main) :=
  OMA.P_mo_456436.counterexample
