import OMAStatements.S_arxiv_1803_08918
import Mathlib

namespace OMA.S_arxiv_1803_08918.Aux
open OMA.S_arxiv_1803_08918 MvPolynomial

variable {n : ℕ} (forms : Bool → MvPolynomial (Fin n) ℂ)

theorem mem1 (b : Bool) :
    rename Sum.inl (forms b) - X (Sum.inr b) ∈ largeIdeal forms :=
  Ideal.subset_span (Or.inr ⟨b, rfl⟩)

theorem mem2 (i : Fin n ⊕ Bool) : (X i : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 ∈ largeIdeal forms :=
  Ideal.subset_span (Or.inl ⟨i, rfl⟩)

theorem mem3 (i : Fin n) : (X i : MvPolynomial (Fin n) ℂ) ^ 2 ∈ smallIdeal forms :=
  Ideal.subset_span (Or.inl ⟨i, rfl⟩)

theorem mem4 (b : Bool) : forms b ^ 2 ∈ smallIdeal forms :=
  Ideal.subset_span (Or.inr ⟨b, rfl⟩)

noncomputable def fmap : (MvPolynomial (Fin n) ℂ ⧸ smallIdeal forms) →ₐ[ℂ]
    (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal forms) :=
  Ideal.Quotient.liftₐ (smallIdeal forms)
    ((Ideal.Quotient.mkₐ ℂ (largeIdeal forms)).comp (rename Sum.inl)) (by
      intro a ha
      have : smallIdeal forms ≤ RingHom.ker
          (((Ideal.Quotient.mkₐ ℂ (largeIdeal forms)).comp (rename Sum.inl)).toRingHom) := by
        unfold smallIdeal
        rw [Ideal.span_le]
        rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
        · rw [SetLike.mem_coe, RingHom.mem_ker]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, map_pow,
            rename_X, Ideal.Quotient.mkₐ_eq_mk]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem2 forms (Sum.inl i))
        · rw [SetLike.mem_coe, RingHom.mem_ker]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, map_pow,
            Ideal.Quotient.mkₐ_eq_mk]
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          have h := mem1 forms b
          have h2 := mem2 forms (Sum.inr b)
          have : (rename Sum.inl (forms b) : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 =
              (rename Sum.inl (forms b) - X (Sum.inr b)) * (rename Sum.inl (forms b) + X (Sum.inr b))
                + X (Sum.inr b) ^ 2 := by ring
          change (rename Sum.inl (forms b) : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 ∈ _
          rw [this]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) h2
      exact this ha)

noncomputable def gmap : (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal forms) →ₐ[ℂ]
    (MvPolynomial (Fin n) ℂ ⧸ smallIdeal forms) :=
  Ideal.Quotient.liftₐ (largeIdeal forms)
    (aeval (Sum.elim (fun i => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (X i))
      (fun b => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (forms b)))) (by
      intro a ha
      have hmk : ∀ p : MvPolynomial (Fin n) ℂ,
          aeval (fun i => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (X i)) p
            = Ideal.Quotient.mkₐ ℂ (smallIdeal forms) p := fun p => by
        have := aeval_unique (Ideal.Quotient.mkₐ ℂ (smallIdeal forms) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] _)
        exact (congrArg (fun F => F p) this).symm
      have : largeIdeal forms ≤ RingHom.ker (aeval (R := ℂ)
          (Sum.elim (fun i => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (X i))
            (fun b => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (forms b)))).toRingHom := by
        unfold largeIdeal
        rw [Ideal.span_le]
        rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
        · rw [SetLike.mem_coe, RingHom.mem_ker]
          rcases i with i | b
          · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X, Sum.elim_inl]
            rw [← map_pow]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem3 forms i)
          · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X, Sum.elim_inr]
            rw [← map_pow]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem4 forms b)
        · rw [SetLike.mem_coe, RingHom.mem_ker]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, aeval_X, Sum.elim_inr,
            aeval_rename]
          have : (Sum.elim (fun i => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (X i))
            (fun b => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (forms b)) ∘ Sum.inl)
              = fun i => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (X i) := rfl
          rw [this, hmk, sub_self]
      exact this ha)

theorem fmap_mk (p : MvPolynomial (Fin n) ℂ) :
    fmap forms (Ideal.Quotient.mk (smallIdeal forms) p) =
      Ideal.Quotient.mk (largeIdeal forms) (rename Sum.inl p) := rfl

theorem gmap_mk (p : MvPolynomial (Fin n ⊕ Bool) ℂ) :
    gmap forms (Ideal.Quotient.mk (largeIdeal forms) p) =
      aeval (Sum.elim (fun i => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (X i))
      (fun b => Ideal.Quotient.mkₐ ℂ (smallIdeal forms) (forms b))) p := rfl

end OMA.S_arxiv_1803_08918.Aux

open OMA.S_arxiv_1803_08918 OMA.S_arxiv_1803_08918.Aux MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l forms
  refine ⟨AlgEquiv.ofAlgHom (fmap forms) (gmap forms) ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro b
    rcases b with i | b
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, gmap_mk, aeval_X,
        Sum.elim_inl, fmap_mk, rename_X]
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, gmap_mk, aeval_X,
        Sum.elim_inr, fmap_mk]
      exact Ideal.Quotient.eq.mpr (mem1 forms b)
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, gmap_mk, aeval_X,
      Sum.elim_inl, fmap_mk, rename_X]
