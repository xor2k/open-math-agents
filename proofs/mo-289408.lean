import OMAStatements.S_mo_289408

open NormedSpace
open scoped NNReal

namespace OMA.S_mo_289408

/-- adapted from `isClosed_range_comp` in proofs/mo-113790.lean -/
private theorem closed_range_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (i : E →L[ℝ] F) (r : F →L[ℝ] G) (hi : IsClosed (Set.range i))
    (hr : Function.Surjective r) [FiniteDimensional ℝ r.ker] :
    IsClosed (Set.range (r.comp i)) := by
  rw [← (r.isQuotientMap hr).isClosed_preimage]
  change IsClosed (↑((LinearMap.range (r.comp i).toLinearMap).comap r.toLinearMap) : Set F)
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, Submodule.comap_map_eq]
  exact Submodule.isClosed_sup_finiteDimensional _ _ hi

private theorem exists_norming_of_antilipschitz {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E →L[ℝ] StrongDual ℝ V) {K : ℝ≥0} (hK : AntilipschitzWith K A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : E, ∃ f : V, ‖f‖ ≤ 1 ∧ ‖z‖ ≤ C * ‖A z f‖ := by
  let C : ℝ := (K : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun z => ?_⟩
  by_cases hz : z = 0
  · subst z
    exact ⟨0, by simp, by simp⟩
  have hbound : ‖z‖ ≤ (K : ℝ) * ‖A z‖ := by
    simpa only [dist_zero_right, map_zero] using hK.le_mul_dist z 0
  have hAz : A z ≠ 0 := fun h => hz (hK.injective (h.trans A.map_zero.symm))
  have hKC : (K : ℝ) < C := lt_add_of_pos_right _ zero_lt_one
  have hlt : ‖z‖ / C < ‖A z‖ :=
    (div_lt_iff₀' hC).2 (hbound.trans_lt (mul_lt_mul_of_pos_right hKC (norm_pos_iff.mpr hAz)))
  obtain ⟨f, hf, hval⟩ := (A z).exists_lt_apply_of_lt_opNorm hlt
  exact ⟨f, hf.le, (div_le_iff₀' hC).1 hval.le⟩

private theorem finite_codimensional_norming {E V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (j : E →ₗᵢ[ℝ] StrongDual ℝ V) (S : V →ₗ[ℝ] F)
    (hS : ∀ z : E, (∀ f : V, S f = 0 → j z f = 0) → z = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : E, ∃ f : V,
      S f = 0 ∧ ‖f‖ ≤ 1 ∧ ‖z‖ ≤ C * ‖j z f‖ := by
  let M := LinearMap.ker S
  -- adapted from `OMA.solution` in proofs/mo-241747.lean
  let r : StrongDual ℝ V →L[ℝ] StrongDual ℝ M :=
    (ContinuousLinearMap.compL ℝ M V ℝ).flip M.subtypeL
  have hr : Function.Surjective r := by
    intro g
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq M g
    exact ⟨f, ContinuousLinearMap.ext hf⟩
  have : FiniteDimensional ℝ M.dualAnnihilator := by
    rw [← S.range_dualMap_eq_dualAnnihilator_ker]
    infer_instance
  let lift : r.ker →ₗ[ℝ] M.dualAnnihilator :=
    ((ContinuousLinearMap.coeLM ℝ).comp r.ker.subtype).codRestrict _ (fun g => by
      refine (Submodule.mem_dualAnnihilator _).2 fun f hf => ?_
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp g.property) (⟨f, hf⟩ : M))
  have : FiniteDimensional ℝ r.ker := by
    refine FiniteDimensional.of_injective (K := ℝ) (V₂ := ↥M.dualAnnihilator) lift ?_
    intro f g h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro y
    exact DFunLike.congr_fun (congrArg Subtype.val h) y
  let A : E →L[ℝ] StrongDual ℝ M := r.comp j.toContinuousLinearMap
  have hA : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    intro z hz
    refine hS z fun f hf => ?_
    exact DFunLike.congr_fun hz (⟨f, hf⟩ : M)
  have hi : IsClosed (Set.range j) := j.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace (StrongDual ℝ V) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℝ) (E := V) (F := ℝ)
  have : CompleteSpace (StrongDual ℝ M) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℝ) (E := M) (F := ℝ)
  have hclosed : IsClosed (Set.range A) := by
    change IsClosed (Set.range (r.comp j.toContinuousLinearMap))
    exact closed_range_comp (E := E) (F := StrongDual ℝ V) (G := StrongDual ℝ M)
      j.toContinuousLinearMap r hi hr
  obtain ⟨K, hK⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range
    (𝕜 := ℝ) (E := E) (F := StrongDual ℝ M) A hA hclosed
  obtain ⟨C, hC, hnorm⟩ := exists_norming_of_antilipschitz (E := E) (V := M) A hK
  refine ⟨C, hC, fun z => ?_⟩
  obtain ⟨f, hf, hz⟩ := hnorm z
  exact ⟨f.val, f.property, hf, hz⟩

end OMA.S_mo_289408

theorem OMA.solution : type_of% @OMA.S_mo_289408.main := by
  intro X _ _ _ Y _ n T hT
  let S : StrongDual ℝ (X ⧸ Y) →ₗ[ℝ] (Fin n → ℝ) :=
    T.toLinearMap.comp ((ContinuousLinearMap.compL ℝ X (X ⧸ Y) ℝ).flip Y.mkQL).toLinearMap
  exact OMA.S_mo_289408.finite_codimensional_norming
    (E := X ⧸ Y) (V := StrongDual ℝ (X ⧸ Y)) (F := Fin n → ℝ)
    (inclusionInDoubleDualLi ℝ) S hT
