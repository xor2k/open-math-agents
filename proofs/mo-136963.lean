import OMAStatements.S_mo_136963

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace OMA.S_mo_136963

private lemma separatedTest_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} (φ : TimeTest T) (v : V) :
    ∀ᵐ t ∂timeMeasure T, (separatedTest φ v) t = φ.toFun t • v := by
  have hφ : MemLp φ.toFun 2 (timeMeasure T) :=
    φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
  have h1 := ((ContinuousLinearMap.lsmul ℝ ℝ).flip v).coeFn_compLp (hφ.toLp φ.toFun)
  have h2 := hφ.coeFn_toLp
  filter_upwards [h1, h2] with t ht1 ht2
  change (((ContinuousLinearMap.lsmul ℝ ℝ).flip.compLpL₂ 2 (timeMeasure T)).flip
    (hφ.toLp φ.toFun) v) t = φ.toFun t • v
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compLpL₂_apply_apply]
  change (((ContinuousLinearMap.lsmul ℝ ℝ).flip v).compLp (hφ.toLp φ.toFun)) t = φ.toFun t • v
  rw [ht1, ht2]
  simp

private lemma deriv_smul_integrable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} (i : V →L[ℝ] H) (u : TimeSpace V T) (φ : TimeTest T) :
    Integrable (fun t => deriv φ.toFun t • i (u t)) (timeMeasure T) := by
  have h_dφ : MemLp (deriv φ.toFun) 2 (timeMeasure T) :=
    (φ.smooth.continuous_deriv (by simp)).memLp_of_hasCompactSupport φ.compact.deriv
  have h_iu : MemLp (fun t => i (u t)) 2 (timeMeasure T) := i.comp_memLp u
  exact memLp_one_iff_integrable.mp (h_iu.smul h_dφ)

end OMA.S_mo_136963

theorem OMA.solution : type_of% @OMA.S_mo_136963.main := by
  intro V H _ _ _ _ _ _ T _ i _ _ A u f u₀ ⟨h_eq, h_init⟩
  refine ⟨⟨f - A.onTime u, ?_, sub_add_cancel f (A.onTime u)⟩, h_init⟩
  intro φ
  ext v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, sub_apply, innerSL_apply_apply]
  have h_int := OMA.S_mo_136963.deriv_smul_integrable i u φ
  have h_lhs : inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂OMA.S_mo_136963.timeMeasure T) (i v) =
      ∫ t, deriv φ.toFun t * inner ℝ (i (u t)) (i v) ∂OMA.S_mo_136963.timeMeasure T := by
    rw [real_inner_comm, ← innerSL_apply_apply ℝ (i v),
      ← ContinuousLinearMap.integral_comp_comm _ h_int]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm]
  have h_rhs : A.onTime u (OMA.S_mo_136963.separatedTest φ v) =
      ∫ t, φ.toFun t * A.atTime t (u t) v ∂OMA.S_mo_136963.timeMeasure T := by
    rw [A.pairing]
    refine integral_congr_ae ?_
    filter_upwards [OMA.S_mo_136963.separatedTest_ae φ v] with t ht
    rw [ht, ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [h_lhs, h_rhs]
  linarith [h_eq v φ]
