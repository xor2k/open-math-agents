import OMAStatements.S_mo_229283

open scoped Pointwise

-- Compilation and axiom checks remain unverified because lean_mcp is unavailable.

theorem OMA.solution : type_of% @OMA.S_mo_229283.main := by
  intro R P _ _ _ _ _ _ _ x m u hx hu C
  have hsup : C ⊔ Ideal.span {x} • (⊤ : Submodule R P) = ⊤ := by
    rw [sup_comm, ← Submodule.map_mkQ_eq_top]
    unfold C OMA.S_mo_229283.liftSpan
    rw [Submodule.map_span, ← Set.range_comp]
    exact hu
  obtain ⟨r, hr, hrc⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I := Ideal.span {x}) (N := C)
      (N' := (⊤ : Submodule R P)) (P := ⊤)
      Module.Finite.fg_top le_rfl hsup.ge
  have hr0 : r ≠ 0 := by
    intro he
    apply hx.not_dvd_one
    apply Ideal.mem_span_singleton.mp
    simpa only [he, zero_sub, neg_neg] using (Ideal.span {x}).neg_mem hr
  have hmem (p : P) : r • p ∈ C :=
    hrc (Submodule.smul_mem_pointwise_smul p r ⊤ Submodule.mem_top)
  have hq (p : P) : C.mkQ p = 0 ↔ p ∈ C := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h a p _ _
    exact h.ge Submodule.mem_top
  · intro hs
    apply top_unique
    intro p _
    exact hs r p hr0 (hmem p)
  · intro h
    haveI : Subsingleton (P ⧸ C) :=
      Submodule.Quotient.subsingleton_iff.mpr h
    exact ⟨Unit, 0, fun a b _ => Subsingleton.elim a b⟩
  · rintro ⟨ι, f, hf⟩
    apply top_unique
    intro p _
    have hz : C.mkQ (r • p) = 0 := (hq _).mpr (hmem p)
    rw [map_smul] at hz
    have hfz : r • f (C.mkQ p) = 0 := by
      rw [← map_smul, hz, map_zero]
    apply (hq p).mp
    apply hf
    rw [map_zero]
    exact (smul_eq_zero_iff_right hr0).mp hfz
