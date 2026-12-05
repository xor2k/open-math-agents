import OMAStatements.S_mo_291980

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_291980.main := by
  constructor
  · let shear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := fun p => (p.1, p.2 + |p.1|)
        invFun := fun p => (p.1, p.2 - |p.1|)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨shear, Set.ext fun p => ⟨?_, ?_⟩⟩
    · rintro ⟨q, hq, rfl⟩
      change q.2 = 0 at hq
      change q.2 + |q.1| = |q.1|
      rw [hq, zero_add]
    · intro hp
      change p.2 = |p.1| at hp
      refine ⟨(p.1, 0), rfl, ?_⟩
      change (p.1, 0 + |p.1|) = p
      simp [← hp]
  · rintro ⟨h, hh, hg, himage⟩
    have hh' : Differentiable ℝ h := hh.differentiable (by simp)
    have hg' : Differentiable ℝ h.symm := hg.differentiable (by simp)
    let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ h.symm 0
    let L : (ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp D
    have hD : HasFDerivAt h.symm D 0 := (hg' 0).hasFDerivAt
    have hL : HasFDerivAt (fun p => (h.symm p).2) L 0 := hD.snd
    have inverseAxis (p : ℝ × ℝ) (hp : p.2 = |p.1|) : (h.symm p).2 = 0 := by
      have hp' : p ∈ h '' {q : ℝ × ℝ | q.2 = 0} := by
        rw [himage]
        exact hp
      obtain ⟨q, hq, rfl⟩ := hp'
      change q.2 = 0 at hq
      simpa only [Equiv.symm_apply_apply] using hq
    -- Along each ray the second coordinate of the inverse is constant.
    have rayDerivative (v : ℝ × ℝ)
        (hv : ∀ t : ℝ, 0 ≤ t → (t • v).2 = |(t • v).1|) : L v = 0 := by
      have hray : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id' (x := (0 : ℝ))).smul_const v
      have hcomp : HasDerivAt (fun t : ℝ => (h.symm (t • v)).2) (L v) 0 :=
        hL.comp_hasDerivAt_of_eq 0 hray (by simp)
      have hvanish (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : (h.symm (t • v)).2 = 0 :=
        inverseAxis (t • v) (hv t ht)
      have hconst : HasDerivWithinAt (fun t : ℝ => (h.symm (t • v)).2)
          0 (Set.Ici 0) 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr hvanish
          (hvanish 0 (by simp))
      exact (hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hconst.derivWithin (uniqueDiffWithinAt_Ici 0))
    have hpos : L (1, 1) = 0 := rayDerivative (1, 1) fun t ht => by
      simp [abs_of_nonneg ht]
    have hneg : L (-1, 1) = 0 := rayDerivative (-1, 1) fun t ht => by
      simp [abs_of_nonneg ht]
    have hzero (v : ℝ × ℝ) : L v = 0 := by
      have hv : v = ((v.2 + v.1) / 2) • (1, 1) + ((v.2 - v.1) / 2) • (-1, 1) := by
        apply Prod.ext <;> simp <;> ring
      rw [hv, map_add, map_smul, map_smul, hpos, hneg]
      simp
    -- The derivative of the inverse has a right inverse by the chain rule.
    have hD' : HasFDerivAt h.symm D (h (h.symm 0)) := by
      simpa only [Equiv.apply_symm_apply] using hD
    have hchain := hD'.comp (h.symm 0) (hh' (h.symm 0)).hasFDerivAt
    have hright : HasFDerivAt id (D.comp (fderiv ℝ h (h.symm 0))) (h.symm 0) := by
      have heq : (h.symm : (ℝ × ℝ) → (ℝ × ℝ)) ∘ h = id :=
        funext h.symm_apply_apply
      rwa [heq] at hchain
    have hidentity := hright.unique (hasFDerivAt_id (h.symm 0))
    have hvertical := congrArg (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => (A (0, 1)).2) hidentity
    have hone : L (fderiv ℝ h (h.symm 0) (0, 1)) = 1 := hvertical
    exact zero_ne_one ((hzero _).symm.trans hone)
