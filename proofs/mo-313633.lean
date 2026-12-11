import OMAStatements.S_mo_313633

open scoped TensorProduct
open Algebra.TensorProduct

namespace OMA.Helper313633

theorem baseChange_triv {S A H T : Type*} [CommRing S] [CommRing A] [CommRing H] [CommRing T]
    [Algebra S A] [Algebra S H] [Algebra S T] (p : A →ₐ[S] T)
    (e : (A ⊗[S] A) ≃ₐ[A] (A ⊗[S] H)) :
    ∃ triv : (T ⊗[S] A) ≃ₐ[T] (T ⊗[S] H), ∀ a : A, triv (1 ⊗ₜ[S] a) =
      Algebra.TensorProduct.map p (AlgHom.id S H) (e (1 ⊗ₜ[S] a)) := by
  letI : Algebra A T := p.toRingHom.toAlgebra
  haveI : IsScalarTower S A T :=
    IsScalarTower.of_algebraMap_eq (fun s => (p.commutes s).symm)
  have key : ∀ x : A ⊗[S] H,
      cancelBaseChange S A T T H (1 ⊗ₜ[A] x) = Algebra.TensorProduct.map p (AlgHom.id S H) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a' h =>
      rw [cancelBaseChange_tmul]
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  refine ⟨((cancelBaseChange S A T T A).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl e)).trans (cancelBaseChange S A T T H), ?_⟩
  intro a
  simp only [AlgEquiv.trans_apply, cancelBaseChange_symm_tmul]
  rw [Algebra.TensorProduct.congr_apply]
  simp only [map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply]
  exact key _

end OMA.Helper313633

theorem OMA.solution : type_of% @OMA.S_mo_313633.main := by
  intro R A H _ _ _ _ _ _ _
  letI : Algebra (PowerSeries R) R := OMA.S_mo_313633.centerAlgebra R
  letI : Algebra (PowerSeries R) (PowerSeries (OMA.S_mo_313633.CentralFiber R A)) :=
        OMA.S_mo_313633.discAlgebra R (OMA.S_mo_313633.CentralFiber R A)
  intro e
  refine ⟨inferInstance, ?_⟩
  have hcc : ∀ x y : PowerSeries (R ⊗[PowerSeries R] A),
      Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) x =
        Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) y →
      PowerSeries.constantCoeff x = PowerSeries.constantCoeff y := by
    intro x y h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
      sub_eq_zero] at h
    exact h
  let f0 : A →+* PowerSeries (R ⊗[PowerSeries R] A) ⧸
      (Ideal.span {PowerSeries.X} : Ideal (PowerSeries (R ⊗[PowerSeries R] A))) :=
    (Ideal.Quotient.mk _).comp (PowerSeries.C.comp
      (includeRight : A →ₐ[PowerSeries R] R ⊗[PowerSeries R] A).toRingHom)
  have hf : ∀ s : PowerSeries R, f0 (algebraMap (PowerSeries R) A s) =
      algebraMap (PowerSeries R) _ s := by
    intro s
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
      sub_eq_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change _ = PowerSeries.coeff 0 (PowerSeries.map _ s)
    rw [PowerSeries.coeff_map]
    simp [Algebra.TensorProduct.algebraMap_apply, RingHom.algebraMap_toAlgebra]
  let f : A →ₐ[PowerSeries R] PowerSeries (R ⊗[PowerSeries R] A) ⧸
      (Ideal.span {PowerSeries.X} : Ideal (PowerSeries (R ⊗[PowerSeries R] A))) :=
    { f0 with commutes' := hf }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  obtain ⟨triv, htriv⟩ := OMA.Helper313633.baseChange_triv g e
  refine ⟨g, triv, ?_, htriv⟩
  intro a
  have := congrArg (fun φ => φ a) hg
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  have h2 := hcc _ _ this
  simpa [f, f0] using h2
