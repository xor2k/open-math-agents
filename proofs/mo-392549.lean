import OMAStatements.S_mo_392549

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392549.main) := by
  intro h
  let U : (Spec (.of ℚ)).Opens := ⊥
  let V : Scheme := U
  let w : V ⟶ Spec (.of ℚ) := U.ι
  have hw_qc : QuasiCompact w := ⟨fun W _ _ => by
    have : w ⁻¹' W = ∅ := Set.eq_empty_of_forall_notMem fun x _ => x.2
    rw [this]
    exact isCompact_empty⟩
  obtain ⟨f, _⟩ := h V w inferInstance inferInstance inferInstance hw_qc fun K _ _ _ _ _ x =>
    False.elim x.2
  exact (f (IsLocalRing.closedPoint ℚ)).2
