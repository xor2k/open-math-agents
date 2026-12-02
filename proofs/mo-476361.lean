import OMAStatements.S_mo_476361
import Mathlib

open MeasureTheory

private lemma surjective_inclusionInDoubleDualWeak (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
  intro Φ
  let Φ' : StrongDual ℝ (StrongDual ℝ H) := (StrongDual.toWeakDual (𝕜 := ℝ) (E := StrongDual ℝ H)).symm Φ
  let toDual : H →L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap
  let x : H := (InnerProductSpace.toDual ℝ H).symm (Φ'.comp toDual)
  refine ⟨toWeakSpace ℝ H x, ?_⟩
  apply (StrongDual.toWeakDual (𝕜 := ℝ) (E := StrongDual ℝ H)).symm.injective
  apply ContinuousLinearMap.ext
  intro φ
  change φ x = Φ φ
  have hφ : φ = toDual ((InnerProductSpace.toDual ℝ H).symm φ) :=
    ((InnerProductSpace.toDual ℝ H).apply_symm_apply φ).symm
  rw [hφ]
  have hx : Φ' (toDual ((InnerProductSpace.toDual ℝ H).symm φ)) =
      (InnerProductSpace.toDual ℝ H) x ((InnerProductSpace.toDual ℝ H).symm φ) := by
    change (Φ'.comp toDual) ((InnerProductSpace.toDual ℝ H).symm φ) = _
    simp [x]
  change (toDual ((InnerProductSpace.toDual ℝ H).symm φ)) x =
    Φ' (toDual ((InnerProductSpace.toDual ℝ H).symm φ))
  rw [hx]
  simp only [toDual, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, InnerProductSpace.toDual_apply_apply,
    real_inner_comm]

theorem OMA.solution : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hYc hYconv
  let E := EuclideanSpace ℝ (Fin p)
  let H := Lp E 2 μ
  let A : Set H := {f : H | ∀ᵐ x ∂μ, f x ∈ Y}
  have hA_conv : Convex ℝ A := by
    intro f hf g hg a b ha hb hab
    have hadd : ∀ᵐ x ∂μ, (a • f + b • g) x = a • f x + b • g x := by
      filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply, hx2, hx3, Pi.smul_apply, Pi.smul_apply]
    filter_upwards [hf, hg, hadd] with x hfx hgx hxy
    rw [hxy]
    exact hYconv hfx hgx ha hb hab
  have hA_closed : IsClosed A := by
    rw [← isSeqClosed_iff_isClosed]
    intro f_seq f hf_mem hf_lim
    obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hf_lim).exists_seq_tendsto_ae
    have h_ae : ∀ᵐ x ∂μ, ∀ n, f_seq (φ n) x ∈ Y := ae_all_iff.2 fun n ↦ hf_mem (φ n)
    filter_upwards [hφ, h_ae] with x hfx hx_mem
    exact hYc.isClosed.mem_of_tendsto hfx (Filter.Eventually.of_forall hx_mem)
  have hA_bdd : Bornology.IsBounded A := by
    obtain ⟨C, hC⟩ := hYc.isBounded.exists_norm_le
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨(measureUnivNNReal μ ^ (2 : ENNReal).toReal⁻¹ : ℝ) * max C 0, ?_⟩
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Lp.norm_le_of_ae_bound (le_max_right C 0) ?_
    filter_upwards [hf] with x hfx
    exact (hC (f x) hfx).trans (le_max_left C 0)
  have h_eq : (toWeakSpace ℝ H '' A) = closure (toWeakSpace ℝ H '' A) := by
    rw [← hA_conv.toWeakSpace_closure ℝ, hA_closed.closure_eq]
  rw [h_eq]
  refine NormedSpace.isCompact_closure_of_isBounded ℝ H (toWeakSpace ℝ H '' A) ?_ ?_
  · rwa [(toWeakSpace ℝ H).injective.preimage_image]
  · rw [(surjective_inclusionInDoubleDualWeak H).range_eq]
    exact Set.subset_univ _
