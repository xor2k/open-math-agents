import OMAStatements.S_mo_262824

theorem OMA.solution : type_of% @OMA.S_mo_262824.main := by
  intro R L _ _ _ z
  rw [Subring.mem_center_iff]
  refine ⟨fun h x => (h _).symm, fun h a => ?_⟩
  have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom R L) :=
    RingCon.mkₐ_surjective (α := R) (UniversalEnvelopingAlgebra.ringCon R L)
  obtain ⟨t, rfl⟩ := hs a
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι x => exact (h x).symm
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
