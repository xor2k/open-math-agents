import OMAStatements.S_mo_453718

open Set
open scoped ContDiff

namespace OMA.Mo453718Aux

open OMA.S_mo_453718

private theorem sup_bdd {X : Type*} [TopologicalSpace X] {K : Set X}
    {f : X → ℝ} (hK : IsCompact K) (hf : ContinuousOn f K) :
    BddAbove (insert 0 (f '' K)) :=
  ((hK.image_of_continuousOn hf).bddAbove).insert 0

private theorem inverse_bound {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] G) (v : E) {B R : ℝ} (hB : 0 ≤ B)
    (he : ‖e.symm.toContinuousLinearMap‖ ≤ B) (hv : ‖e v‖ ≤ R) :
    ‖v‖ ≤ B * R := by
  calc
    ‖v‖ = ‖e.symm.toContinuousLinearMap (e v)‖ := by simp
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e v‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ B * ‖e v‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ B * R := mul_le_mul_of_nonneg_left hv hB

end OMA.Mo453718Aux

open OMA.S_mo_453718 OMA.Mo453718Aux

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_453718.main := by
  intro d n _ _ F K hKU hK
  have hγnorm := (continuous_norm (E := V n →L[ℝ] W d n)).comp_continuousOn F.hg
  have hjnorm := (continuous_norm (E := EuclideanSpace ℝ (Fin d × Fin n) →L[ℝ] W d n)).comp_continuousOn F.hj
  have hinorm := (continuous_norm (E := EuclideanSpace ℝ (Fin n) →L[ℝ] V n)).comp_continuousOn F.hi
  have hpair : ContinuousOn (fun x =>
      max ‖(F.tensor x).symm.toContinuousLinearMap‖ ‖F.gamma x‖) F.U :=
    by
      exact ContinuousOn.sup hjnorm hγnorm
  have hcont : ContinuousOn (fun x =>
      max ‖(F.fiber x).symm.toContinuousLinearMap‖
        (max ‖(F.tensor x).symm.toContinuousLinearMap‖ ‖F.gamma x‖)) K :=
    (ContinuousOn.sup hinorm hpair).mono hKU
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcont).bddAbove
  let B : ℝ := max 1 M
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound (x) (hx : x ∈ K) :
      max ‖(F.fiber x).symm.toContinuousLinearMap‖
        (max ‖(F.tensor x).symm.toContinuousLinearMap‖ ‖F.gamma x‖) ≤ B :=
    (hM (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  let C : ℝ := B + B * B
  have hC : 0 < C := add_pos hB (mul_pos hB hB)
  refine ⟨C, hC, ?_⟩
  intro s hs
  have hcov : ContinuousOn (cov F s) F.U :=
    (hs.continuousOn_fderiv_of_isOpen F.isOpen (by simp)).add
      (F.hg.clm_apply hs.continuousOn)
  have hfcont : ContinuousOn (fun x => ‖F.fiber x (s x)‖) K :=
    (F.hf.clm_apply hs.continuousOn).norm.mono hKU
  have htcont : ContinuousOn (fun x => ‖F.tensor x (cov F s x)‖) K :=
    (F.ht.clm_apply hcov).norm.mono hKU
  have hf := sup_bdd hK hfcont
  have ht := sup_bdd hK htcont
  let R : ℝ := max (supK K (fun x => ‖F.fiber x (s x)‖))
    (supK K (fun x => ‖F.tensor x (cov F s x)‖))
  have hR : 0 ≤ R := (le_csSup hf (mem_insert _ _)).trans (le_max_left _ _)
  change supK K (fun x => max ‖s x‖ (⨆ i : Fin d, ‖fderiv ℝ s x (Pi.single i 1)‖)) ≤ C * R
  apply csSup_le ⟨0, mem_insert _ _⟩
  intro y hy
  rcases mem_insert_iff.mp hy with rfl | ⟨x, hx, rfl⟩
  · exact mul_nonneg hC.le hR
  have hsx : ‖s x‖ ≤ B * R :=
    inverse_bound (F.fiber x) (s x) hB.le ((le_max_left _ _).trans (hbound x hx))
      ((le_csSup hf (mem_insert_of_mem _ (mem_image_of_mem _ hx))).trans (le_max_left _ _))
  have htx : ‖cov F s x‖ ≤ B * R :=
    inverse_bound (F.tensor x) (cov F s x) hB.le
      ((le_max_left _ _).trans ((le_max_right _ _).trans (hbound x hx)))
      ((le_csSup ht (mem_insert_of_mem _ (mem_image_of_mem _ hx))).trans (le_max_right _ _))
  have hgx : ‖F.gamma x (s x)‖ ≤ B * (B * R) := calc
    _ ≤ ‖F.gamma x‖ * ‖s x‖ := (F.gamma x).le_opNorm _
    _ ≤ B * ‖s x‖ := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hbound x hx))) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsx hB.le
  have hderiv : ‖fderiv ℝ s x‖ ≤ C * R := calc
    ‖fderiv ℝ s x‖ = ‖cov F s x - F.gamma x (s x)‖ := by simp [cov]
    _ ≤ ‖cov F s x‖ + ‖F.gamma x (s x)‖ := norm_sub_le _ _
    _ ≤ B * R + B * (B * R) := add_le_add htx hgx
    _ = C * R := by dsimp [C]; ring
  refine max_le (hsx.trans (mul_le_mul_of_nonneg_right ?_ hR)) ?_
  · exact le_add_of_nonneg_right (mul_nonneg hB.le hB.le)
  · apply ciSup_le
    intro i
    exact (by simpa [Pi.norm_single] using (fderiv ℝ s x).le_opNorm (Pi.single i 1) :
      ‖fderiv ℝ s x (Pi.single i 1)‖ ≤ ‖fderiv ℝ s x‖).trans hderiv
