import OMAStatements.S_mo_229283

open scoped Pointwise

open OMA.S_mo_229283

theorem OMA.solution : type_of% @OMA.S_mo_229283.main := by
  intro R P _ _ _ _ _ _ _ x m u hx hspan
  let I : Ideal R := Ideal.span {x}
  let C : Submodule R P := liftSpan u
  change (C = ⊤ ↔ _) ∧ (C = ⊤ ↔ _)
  have hmap : C.map (I • (⊤ : Submodule R P)).mkQ = ⊤ := by
    change (Submodule.span R (Set.range u)).map _ = _
    rw [Submodule.map_span, ← Set.range_comp]
    exact hspan
  have hsup : C ⊔ I • (⊤ : Submodule R P) = ⊤ := by
    rw [sup_comm, ← Submodule.map_mkQ_eq_top]
    exact hmap
  -- The determinant trick gives a scalar congruent to one modulo x that annihilates P/C.
  -- adapted from `OMA.P_mo_97104.main` in mo-97104.lean
  obtain ⟨r, hr, hsmul⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := R) (M := P)) le_rfl hsup.ge
  have hr_ne : r ≠ 0 := by
    intro hr0
    have h1 : (1 : R) ∈ I := by simpa [hr0] using I.neg_mem hr
    exact hx.not_isUnit (Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one I).mpr h1))
  have hsat : C = ⊤ ↔ ∀ (a : R) (p : P), a ≠ 0 → a • p ∈ C → p ∈ C := by
    constructor
    · intro h
      simp [h]
    · intro h
      exact top_unique fun p hp => h r p hr_ne
        (hsmul (Submodule.smul_mem_pointwise_smul p r ⊤ hp))
  refine ⟨hsat, ?_⟩
  constructor
  · intro h
    have hquot := Submodule.Quotient.subsingleton_iff.mpr h
    exact ⟨PUnit, 0, fun a b _ => hquot.elim a b⟩
  · rintro ⟨ι, f, hf⟩
    apply hsat.mpr
    intro a p ha hp
    have hq : C.mkQ (a • p) = 0 := (Submodule.Quotient.mk_eq_zero C).mpr hp
    have hzero : a • f (C.mkQ p) = 0 := by
      rw [← map_smul, ← map_smul, hq, map_zero]
    apply (Submodule.Quotient.mk_eq_zero C).mp
    apply hf
    rw [map_zero]
    exact (smul_eq_zero_iff_right ha).mp hzero
