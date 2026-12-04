import OMAStatements.S_mo_186671

open OMA.S_mo_186671

theorem OMA.solution : type_of% @OMA.S_mo_186671.main := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  let f := (algebraicClosure ℚ ℂ).subtype
  have hf : Function.Injective f := Subtype.val_injective
  have hd : (p.map f).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hf]
    exact ne_of_gt hi.degree_pos
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map f) hd
  change Polynomial.eval x (p.map f) = 0 at hx
  have he : Polynomial.aeval x p = 0 := by
    rw [Polynomial.eval_map] at hx
    exact hx
  have hix : IsIntegral (algebraicClosure ℚ ℂ) x := ⟨p, hp, he⟩
  let integralClosure : Algebra.IsIntegral ℚ (algebraicClosure ℚ ℂ) := by
    constructor
    intro a
    exact IntermediateField.isIntegral_iff.mpr (mem_algebraicClosure_iff'.mp a.property)
  have hiq : IsIntegral ℚ x := isIntegral_trans x hix
  let y : algebraicClosure ℚ ℂ := ⟨x, mem_algebraicClosure_iff'.mpr hiq⟩
  refine ⟨y, hf ?_⟩
  rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
  exact hx
