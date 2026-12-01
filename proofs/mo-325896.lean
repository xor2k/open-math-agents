import OMAStatements.S_mo_325896

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_325896.main := by
  intro k _ _ p _ _ relation J
  let evaluate : Polynomial (Polynomial k) →ₐ[Polynomial k] Polynomial k :=
    aeval (-(X ^ p) : Polynomial k)
  have hker : J ≤ RingHom.ker evaluate.toRingHom := by
    apply Ideal.span_le.mpr
    intro q hq
    obtain rfl : q = relation := Set.mem_singleton_iff.mp hq
    change evaluate (C (X ^ p) + X) = 0
    simp [evaluate]
  have hzero (q : Polynomial (Polynomial k)) (hq : q ∈ J) : evaluate q = 0 := hker hq
  let f := Ideal.Quotient.liftₐ J evaluate hzero
  have eval_mk (q : Polynomial (Polynomial k)) :
      f (Ideal.Quotient.mk J q) = evaluate q :=
    AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J evaluate hzero) q
  let g := Algebra.ofId (Polynomial k) (Polynomial (Polynomial k) ⧸ J)
  have fg : f.comp g = AlgHom.id (Polynomial k) (Polynomial k) :=
    Subsingleton.elim _ _
  have gf : g.comp f = AlgHom.id (Polynomial k) _ := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    change g (f (Ideal.Quotient.mk J X)) = Ideal.Quotient.mk J X
    simp only [eval_mk, evaluate, aeval_X]
    have hrelation : Ideal.Quotient.mk J (C (X ^ p) + X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton relation))
    rw [map_add] at hrelation
    change Ideal.Quotient.mk J (C (-(X ^ p))) = Ideal.Quotient.mk J X
    rw [map_neg, map_neg]
    exact (eq_neg_of_add_eq_zero_right hrelation).symm
  refine ⟨(AlgEquiv.ofAlgHom f g fg gf).restrictScalars k, ?_, ?_⟩
  · change f (Ideal.Quotient.mk J (C X)) = X
    simp [eval_mk, evaluate]
  · change f (Ideal.Quotient.mk J X) = -(X ^ p)
    simp [eval_mk, evaluate]
