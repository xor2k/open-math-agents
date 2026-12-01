import OMAStatements.S_mo_256621

namespace OMA.S_mo_256621

-- adapted from `op_closed` in proofs/mo-263532.lean
private theorem restriction_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E) (D : Submodule ℝ E) (hD : IsClosed (D : Set E)) :
    (B.toPMap D).IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph : ((B.toPMap D).graph : Set (E × E)) =
      Prod.fst ⁻¹' (D : Set E) ∩ {p : E × E | p.2 = B p.1} := by
    ext p
    change p ∈ (B.toPMap D).graph ↔ p.1 ∈ D ∧ p.2 = B p.1
    rw [LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨x, hx, hB⟩
      rw [← hx]
      exact ⟨x.property, hB.symm⟩
    · rintro ⟨hp, hB⟩
      exact ⟨⟨p.1, hp⟩, rfl, hB.symm⟩
  rw [hgraph]
  exact (hD.preimage continuous_fst).inter
    (isClosed_eq continuous_snd (B.continuous.comp continuous_fst))

private theorem closure_eq_of_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →ₗ.[ℝ] E} (hA : A.IsClosed) : A.closure = A :=
  LinearPMap.eq_of_eq_graph
    (hA.isClosable.graph_closure_eq_closure_graph.symm.trans
      (IsClosed.submodule_topologicalClosure_eq hA))

end OMA.S_mo_256621

open OMA.S_mo_256621 in
theorem OMA.solution : type_of% @OMA.S_mo_256621.main := by
  let T : ℝ →L[ℝ] Target := ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (1, 0))
  have hT (x : ℝ) : T x = WithLp.toLp 2 (x, 0) := by
    simp [T, ContinuousLinearMap.toSpanSingleton_apply, ← WithLp.toLp_smul]
  have hIso : Isometry T := by
    apply Isometry.of_dist_eq
    intro x y
    rw [hT, hT, WithLp.dist_toLp_fst]
  have hId : T.adjoint.comp T = ContinuousLinearMap.id ℝ ℝ :=
    T.isometry_iff_adjoint_comp_self.mp hIso
  refine ⟨T, hIso.injective, hId, ?_, ?_⟩
  · rw [hId]
    let I : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    have hI : IsSelfAdjoint (I.toPMap ⊤) := by
      rw [LinearPMap.isSelfAdjoint_def,
        I.toPMap_adjoint_eq_adjoint_toPMap_of_dense (p := ⊤) (by simp),
        show I.adjoint = I from ContinuousLinearMap.adjoint_id]
    exact ⟨hI.isClosed.isClosable, by rwa [closure_eq_of_closed hI.isClosed]⟩
  · let D := T.toLinearMap.range
    have hD : IsClosed (D : Set Target) := hIso.isClosedEmbedding.isClosed_range
    have hA := restriction_isClosed (T.comp T.adjoint) D hD
    intro h
    have hDense : Dense (D : Set Target) := by
      have hs := h.2
      rw [closure_eq_of_closed hA] at hs
      exact hs.dense_domain
    have hv : WithLp.toLp 2 (0, 1) ∈ D := by
      change WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) ∈ (D : Set Target)
      simpa only [hD.closure_eq] using hDense (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hv
    have hz := congrArg (fun z : Target => z.snd) ((hT x).symm.trans hx)
    exact zero_ne_one (show (0 : ℝ) = 1 from hz)
