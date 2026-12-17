import OMAStatements.S_mo_138146

open CategoryTheory Limits OMA.S_mo_138146
open scoped ZeroObject

namespace Mo138146

noncomputable local instance : HasDerivedCategory (ModuleCat.{0} QuotientRing) :=
  HasDerivedCategory.standard _

private lemma two_mem : (2 : ℤ) ∈ relationIdeal :=
  Ideal.subset_span (Set.mem_singleton _)

private lemma coequalizes : evalZero ≫ quotientMap = evalTwo ≫ quotientMap := by
  apply CommAlgCat.hom_ext
  apply Polynomial.algHom_ext
  change Ideal.Quotient.mk relationIdeal (Polynomial.aeval (0 : ℤ) Polynomial.X) =
    Ideal.Quotient.mk relationIdeal (Polynomial.aeval (2 : ℤ) Polynomial.X)
  rw [Polynomial.aeval_X, Polynomial.aeval_X, map_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr two_mem).symm

private lemma ring_colimit : Nonempty (IsColimit (Cofork.ofπ quotientMap coequalizes)) := by
  refine ⟨Cofork.IsColimit.mk' _ fun s => ?_⟩
  have h : s.π.hom (2 : ℤ) = 0 := by
    have e := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom s.condition) Polynomial.X
    change s.π.hom (Polynomial.aeval (0 : ℤ) Polynomial.X) =
      s.π.hom (Polynomial.aeval (2 : ℤ) Polynomial.X) at e
    rw [Polynomial.aeval_X, Polynomial.aeval_X, map_zero] at e
    exact e.symm
  have hk : ∀ a : ℤ, a ∈ relationIdeal → s.π.hom a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, h, zero_mul]
  refine ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ relationIdeal s.π.hom hk), ?_, ?_⟩
  · apply CommAlgCat.hom_ext
    exact AlgHom.ext fun _ => rfl
  · intro m hm
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℤ relationIdeal x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hm) a

private lemma nonzero : 𝟙 quotientComplex ≠ 0 := by
  intro he
  let M := ModuleCat.of QuotientRing relationIdeal.Cotangent
  have e : 𝟙 M = 0 := by
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} QuotientRing) (-1)).map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact he
  let t : relationIdeal := ⟨2, two_mem⟩
  have ht : relationIdeal.toCotangent t = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (relationIdeal.toCotangent t)
  have hn := (relationIdeal.toCotangent_eq_zero t).mp ht
  change (2 : ℤ) ∈ (Ideal.span ({2} : Set ℤ)) ^ 2 at hn
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn
  norm_num at hn

end Mo138146

open Mo138146

theorem OMA.solution : type_of% @OMA.S_mo_138146.main := by
  refine ⟨coequalizes, ring_colimit, ?_⟩
  rintro ⟨hc⟩
  apply nonzero
  apply Cofork.IsColimit.hom_ext hc
  simp
