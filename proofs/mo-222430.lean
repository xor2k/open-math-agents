import OMAStatements.S_mo_222430

namespace OMA.S_mo_222430
open NumberField Polynomial

private noncomputable def conjQ : ℂ ≃ₐ[ℚ] ℂ :=
  Complex.conjAe.restrictScalars ℚ

private noncomputable def conjC : C ≃ₐ[ℚ] C where
  toEquiv := conjQ.toEquiv.subtypeEquiv
    (fun z => (map_mem_algebraicClosure_iff conjQ.toAlgHom (x := z)).symm)
  map_mul' x y := Subtype.ext (map_mul conjQ (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add conjQ (x : ℂ) (y : ℂ))
  commutes' q := Subtype.ext (conjQ.commutes q)

end OMA.S_mo_222430

open OMA.S_mo_222430 NumberField Polynomial

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_222430.main := by
  refine ⟨conjC, ?_, ?_⟩
  · have hI : IsIntegral ℚ Complex.I := by
      refine ⟨X ^ 2 + 1, ?_, ?_⟩
      · simpa using (monic_X_pow_add_C (R := ℚ) (n := 2) (a := 1) (by decide))
      · simp [Complex.I_sq]
    let i : C := ⟨Complex.I, mem_algebraicClosure_iff.mpr hI.isAlgebraic⟩
    intro h
    have hi := congrArg (fun e : C ≃ₐ[ℚ] C => ((e i : C) : ℂ).im) h
    change (starRingEnd ℂ Complex.I).im = Complex.I.im at hi
    norm_num at hi
  · intro K _ _ h x
    have hd := Int.isUnit_iff_abs_eq.mp h
    have hn : Module.finrank ℚ K = 1 := by
      have hp : 0 < Module.finrank ℚ K := Module.finrank_pos
      by_contra hn
      have hb := abs_discr_gt_two (K := K) (by omega)
      omega
    have hk : K = ⊥ := IntermediateField.finrank_eq_one_iff.mp hn
    have hx : (x : C) ∈ K := x.property
    have hx' : (x : C) ∈ (⊥ : IntermediateField ℚ C) :=
      (congrArg (fun L : IntermediateField ℚ C => (x : C) ∈ L) hk).mp hx
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx'
    change algebraMap ℚ C q = (x : C) at hq
    rw [← hq, AlgEquiv.commutes]
