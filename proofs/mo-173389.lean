import OMAStatements.S_mo_173389

open scoped BigOperators
open OMA.S_mo_173389

/-- The averaging projector underlying Molien's theorem has the same range as the sum
of the action maps, since the group order is invertible over `ℂ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_173389.main := by
  intro n d k act keep ι _ _ b L
  let ρ : Representation ℂ (G n) (H d k) :=
    { toFun := L
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change act 1 x.val = x.val
        rw [map_one, AlgHom.one_apply]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change act (g * h) x.val = act g (act h x.val)
        rw [map_mul, AlgHom.mul_apply] }
  have hfixed : (⨅ g, LinearMap.ker (L g - LinearMap.id)) = ρ.invariants := by
    ext x
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero, Representation.mem_invariants]
    rfl
  have hcard : (Fintype.card (G n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let _ : Invertible (Fintype.card (G n) : ℂ) := invertibleOfNonzero hcard
  have havg : ρ.averageMap = (Fintype.card (G n) : ℂ)⁻¹ • ∑ g, L g := by
    simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
      Representation.asAlgebraHom_of, invOf_eq_inv]
    rfl
  have hrange : LinearMap.range (∑ g, L g) = ρ.invariants := by
    have h := (ρ.isProj_averageMap).range
    rw [havg, LinearMap.range_smul _ _ (inv_ne_zero hcard)] at h
    exact h
  rw [hfixed, ← hrange, ← map_sum (LinearMap.toMatrix b b),
    Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix]
