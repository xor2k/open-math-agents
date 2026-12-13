import OMAStatements.S_mo_476866
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.KrullDimension.Field

namespace OMA.Mo476866

open MvPolynomial OMA.S_mo_476866

private theorem quotient_comm (R : Type) [CommRing R] (ι : Type)
    (I : TwoSidedIdeal (FreeAlgebra R ι))
    (h : ∀ a b : ι, FreeAlgebra.ι R a * FreeAlgebra.ι R b -
      FreeAlgebra.ι R b * FreeAlgebra.ι R a ∈ I)
    (x y : (TwoSidedIdeal.orderIsoRingCon I).Quotient) : x * y = y * x := by
  let f := I.ringCon.mk'
  obtain ⟨a, rfl⟩ := I.ringCon.mk'_surjective x
  obtain ⟨b, rfl⟩ := I.ringCon.mk'_surjective y
  change Commute (f a) (f b)
  induction a using FreeAlgebra.induction with
  | grade0 r => exact Commute.map (show Commute _ _ from Algebra.commutes r b) f
  | grade1 i =>
    induction b using FreeAlgebra.induction with
    | grade0 r => exact (Commute.map (show Commute _ _ from Algebra.commutes r (FreeAlgebra.ι R i)) f).symm
    | grade1 j =>
      show f (FreeAlgebra.ι R i) * f (FreeAlgebra.ι R j) =
        f (FreeAlgebra.ι R j) * f (FreeAlgebra.ι R i)
      rw [← map_mul, ← map_mul]
      exact Quotient.sound' ((I.rel_iff _ _).mpr (h i j))
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

private noncomputable def symmEquiv (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R ≃ₐ[R] symmetricSubalgebra (Fin n) R :=
  esymmAlgEquiv (Fin n) R (Fintype.card_fin n)

private theorem symm_props (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (symmetricSubalgebra (Fin n) R) ∧
    Algebra.FinitePresentation R (symmetricSubalgebra (Fin n) R) ∧
    ringKrullDim (symmetricSubalgebra (Fin n) R) = ringKrullDim R + n := by
  let e := symmEquiv R n
  refine ⟨isNoetherianRing_of_surjective _ _ e.toRingEquiv.toRingHom e.surjective,
    Algebra.FinitePresentation.equiv e, ?_⟩
  rw [← e.toRingEquiv.ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simp

private theorem localization_dim_le (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
    (M : Submonoid A) [IsLocalization M S] : ringKrullDim S ≤ ringKrullDim A := by
  let e := IsLocalization.primeSpectrumOrderIso M S
  exact Order.krullDim_le_of_strictMono (fun p => (e p).1)
    (fun _ _ h => e.strictMono h)

private theorem gl_props (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (glCharRing R n) ∧ Algebra.FinitePresentation R (glCharRing R n) ∧
    ringKrullDim (glCharRing R n) ≤ ringKrullDim R + (n + 1 : ℕ) := by
  obtain ⟨hN, hF, hD⟩ := symm_props R (n + 1)
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [← hD]
  exact localization_dim_le _ _ (Submonoid.powers (detChar R n))

private theorem gl_lower (k : Type) [Field k] (n : ℕ) :
    (n + 1 : ℕ) ≤ ringKrullDim (glCharRing k n) := by
  let A := symmetricSubalgebra (Fin (n + 1)) k
  let L := glCharRing k n
  let d : A := detChar k n
  let e := symmEquiv k (n + 1)
  have he : e (X (Fin.last n)) = d := by
    change esymmAlgHom (Fin (n + 1)) k (n + 1) (X (Fin.last n)) = d
    simp [esymmAlgHom, d, detChar]
  have hd : d ≠ 0 := by
    rw [← he, ← map_zero e]
    exact fun h => X_ne_zero (Fin.last n) (e.injective h)
  have hd1 : d ≠ 1 := by
    rw [← he, ← map_one e]
    intro h
    have hh := congrArg (constantCoeff (σ := Fin (n + 1)) (R := k)) (e.injective h)
    simp at hh
  let _ : IsDomain L := IsLocalization.Away.isDomain (S := L) hd
  have hinj : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  let v : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.lastCases 1 X
  let g : A →+* MvPolynomial (Fin n) k :=
    ((aeval v).comp e.symm.toAlgHom).toRingHom
  have hg : g d = 1 := by
    rw [← he]
    change aeval v (e.symm (e (X (Fin.last n)))) = 1
    simp [v]
  let f : L →+* MvPolynomial (Fin n) k :=
    IsLocalization.Away.lift d (g := g) (hg ▸ isUnit_one)
  have hf (a : A) : f (algebraMap A L a) = g a := IsLocalization.Away.lift_eq _ _ _
  have hsurj : Function.Surjective f := by
    intro p
    refine ⟨algebraMap A L (e (rename Fin.castSucc p)), ?_⟩
    rw [hf]
    change aeval v (e.symm (e (rename Fin.castSucc p))) = p
    rw [e.symm_apply_apply, aeval_rename]
    have hv : v ∘ Fin.castSucc = X := by
      funext i
      simp [v]
    rw [hv, aeval_X_left_apply]
  have hne : algebraMap A L d - 1 ≠ 0 := by
    exact fun h => hd1 (hinj ((sub_eq_zero.mp h).trans (map_one _).symm))
  have hz : f (algebraMap A L d - 1) = 0 := by simp [hf, hg]
  have hdim := ringKrullDim_succ_le_of_surjective f hsurj
    (mem_nonZeroDivisors_iff_ne_zero.mpr hne) hz
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at hdim
  simpa [Nat.cast_add] using hdim

end OMA.Mo476866

theorem OMA.solution : type_of% @OMA.S_mo_476866.main := by
  refine ⟨OMA.Mo476866.quotient_comm, OMA.Mo476866.symm_props, OMA.Mo476866.gl_props, ?_⟩
  intro k _ n
  apply le_antisymm _ (OMA.Mo476866.gl_lower k n)
  simpa [ringKrullDim_eq_zero_of_field] using (OMA.Mo476866.gl_props k n).2.2
