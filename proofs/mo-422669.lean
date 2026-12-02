import OMAStatements.S_mo_422669

namespace OMA.P_mo_422669

open S_mo_422669
open scoped ContDiff Manifold

/-- The graph of the `n`th power map on the circle. -/
private noncomputable def slope (n : ℕ) : ClosedSubgroup (Circle × Circle) where
  toSubgroup := (powMonoidHom n : Circle →* Circle).graph
  isClosed' := isClosed_eq (continuous_fst.pow n) continuous_snd

private noncomputable def slopeEquiv (n : ℕ) : (slope n).toSubgroup ≃ₜ* Circle where
  toFun x := x.val.1
  invFun z := ⟨(z, z ^ n), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.property)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk (continuous_id.pow n)).subtype_mk _

private def quotientTrivialEquiv {K : Type*} [Group K] [TopologicalSpace K]
    {N : Subgroup K} [N.Normal] (hN : N = ⊥) : (K ⧸ N) ≃ₜ* K := by
  subst N
  exact
    { toMulEquiv := QuotientGroup.quotientBot
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk (⊥ : Subgroup K)).continuous_iff.mpr continuous_id
      continuous_invFun := QuotientGroup.continuous_mk }

private noncomputable def trivial : ClosedSubgroup (Circle × Circle) where
  toSubgroup := ⊥
  isClosed' := isClosed_singleton

private theorem slope_cotoral (n : ℕ) : IsCotoral trivial (slope n) := by
  refine ⟨show trivial.toSubgroup ≤ (slope n).toSubgroup from bot_le, inferInstance, ?_⟩
  let q := quotientTrivialEquiv (Subgroup.bot_subgroupOf (slope n).toSubgroup)
  let e : (Fin 1 → Circle) ≃ₜ* Circle :=
    ContinuousMulEquiv.mk' (Homeomorph.funUnique (Fin 1) Circle) (fun _ _ => rfl)
  exact ⟨1, ⟨(q.trans (slopeEquiv n)).trans e.symm⟩⟩

private theorem slope_injective : Function.Injective slope := by
  intro m n h
  let k := m + n + 1
  let z := Circle.exp (2 * Real.pi / (k : ℝ))
  have hz : IsPrimitiveRoot (z : ℂ) k := by
    have he : (z : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) := by
      change Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) = _
      push_cast
      congr 1
      ring
    rw [he]
    exact Complex.isPrimitiveRoot_exp k (by dsimp [k]; omega)
  have hmem : (z, z ^ m) ∈ (slope n).toSubgroup := by
    rw [← h]
    rfl
  have hp : z ^ n = z ^ m := hmem
  have hpow : (z : ℂ) ^ m = (z : ℂ) ^ n := by
    change (Circle.coeHom z) ^ m = (Circle.coeHom z) ^ n
    simpa only [map_pow] using congrArg Circle.coeHom hp.symm
  exact hz.pow_inj (by dsimp [k]; omega) (by dsimp [k]; omega) hpow

private theorem eq_of_isConjugate {G : Type*} [CommGroup G] [TopologicalSpace G]
    {K L : ClosedSubgroup G} (h : IsConjugate K L) : K = L := by
  obtain ⟨g, hg⟩ := h
  have he : (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
    ext x
    change g * x * g⁻¹ = x
    rw [mul_comm g x, mul_inv_cancel_right]
  exact ClosedSubgroup.toSubgroup_injective (by simpa only [he, Subgroup.map_id] using hg)

end OMA.P_mo_422669

open scoped Manifold in
/-- The two-torus has infinitely many distinct circle subgroups containing the trivial subgroup
cotorally, and its conjugation action is trivial. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422669.main) := by
  intro h
  obtain ⟨s, hs⟩ := h (Circle × Circle) _ _ ((𝓡 1).prod (𝓡 1)) OMA.P_mo_422669.trivial
  have hsub : Set.range OMA.P_mo_422669.slope ⊆ (s : Set _) := by
    rintro K ⟨n, rfl⟩
    obtain ⟨L, hL, hc⟩ := hs _ (OMA.P_mo_422669.slope_cotoral n)
    rwa [OMA.P_mo_422669.eq_of_isConjugate hc]
  exact (Set.infinite_range_of_injective OMA.P_mo_422669.slope_injective)
    (s.finite_toSet.subset hsub)
