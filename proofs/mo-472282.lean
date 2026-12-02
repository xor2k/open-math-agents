import OMAStatements.S_mo_472282

open scoped ContDiff Manifold

namespace OMA.MomentMatrixProof

open Set Topology OMA.S_mo_472282

private abbrev Moments (n : ℕ) := ↥(momentMatrices (n + 1))

private abbrev Parameters (n : ℕ) := (Fin n → ℝ) × (Fin (n + 1) → ℝ)

private def parameterSet (n : ℕ) : Set (Parameters n) :=
  {p | (∀ i, 0 < p.1 i) ∧ (∑ i, p.1 i) < 1}

private theorem isOpen_parameterSet (n : ℕ) : IsOpen (parameterSet n) := by
  have hpos (i : Fin n) :
      IsOpen {p : Parameters n | 0 < p.1 i} :=
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)
  have hsum : IsOpen {p : Parameters n | (∑ i, p.1 i) < 1} :=
    isOpen_lt (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_fst) continuous_const
  have h : parameterSet n =
      (⋂ i : Fin n, {p : Parameters n | 0 < p.1 i}) ∩
        {p : Parameters n | (∑ i, p.1 i) < 1} := by
    ext p
    simp [parameterSet]
  rw [h]
  exact (isOpen_iInter_of_finite hpos).inter hsum

private theorem weight_pos {n : ℕ} (M : Moments n) (i : Fin (n + 1)) :
    0 < M.val 0 i := by
  obtain ⟨c, x, _, hc, hM⟩ := M.property
  simpa [hM] using hc i

-- The zeroth row gives the weights, and dividing the first row by it gives the nodes.
private noncomputable def toParameters {n : ℕ} (M : Moments n) : ↥(parameterSet n) := by
  refine ⟨(fun i => M.val 0 i.succ, fun i => M.val 1 i / M.val 0 i), ?_⟩
  refine ⟨fun i => weight_pos M i.succ, ?_⟩
  obtain ⟨c, x, hsum, hc, hM⟩ := M.property
  simp only [hM, pow_zero, mul_one]
  rw [Fin.sum_univ_succ] at hsum
  linarith [hc 0]

private def weights {n : ℕ} (p : ↥(parameterSet n)) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ i, p.val.1 i) p.val.1

private theorem weights_sum {n : ℕ} (p : ↥(parameterSet n)) :
    ∑ i, weights p i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [weights]

private theorem weights_pos {n : ℕ} (p : ↥(parameterSet n)) (i : Fin (n + 1)) :
    0 < weights p i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact sub_pos.mpr p.property.2
  · exact p.property.1 j

private def fromParameters {n : ℕ} (p : ↥(parameterSet n)) : Moments n :=
  ⟨fun k i => weights p i * p.val.2 i ^ k,
    ⟨weights p, p.val.2, weights_sum p, weights_pos p, fun _ _ => rfl⟩⟩

private theorem from_to {n : ℕ} (M : Moments n) :
    fromParameters (toParameters M) = M := by
  obtain ⟨c, x, hsum, hc, hM⟩ := M.property
  have hzero (i : Fin (n + 1)) : M.val 0 i = c i := by simp [hM]
  have hnode (i : Fin (n + 1)) : M.val 1 i / M.val 0 i = x i := by
    simp [hM, hc i |>.ne']
  have hw (i : Fin (n + 1)) : weights (toParameters M) i = c i := by
    refine Fin.cases ?_ (fun j => hzero j.succ) i
    change 1 - (∑ j : Fin n, M.val 0 j.succ) = c 0
    simp only [hzero]
    rw [Fin.sum_univ_succ] at hsum
    linarith
  apply Subtype.ext
  funext k i
  change weights (toParameters M) i * (M.val 1 i / M.val 0 i) ^ k = M.val k i
  rw [hw, hnode, hM]

private theorem to_from {n : ℕ} (p : ↥(parameterSet n)) :
    toParameters (fromParameters p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    change weights p i.succ * p.val.2 i.succ ^ 0 = p.val.1 i
    simp [weights]
  · funext i
    change weights p i * p.val.2 i ^ 1 / (weights p i * p.val.2 i ^ 0) = p.val.2 i
    simp [(weights_pos p i).ne']

private theorem continuous_toParameters (n : ℕ) : Continuous (@toParameters n) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_pi fun i =>
      (continuous_apply i.succ).comp ((continuous_apply 0).comp continuous_subtype_val)
  · refine continuous_pi fun i => Continuous.div ?_ ?_ (fun M => (weight_pos M i).ne')
    · exact (continuous_apply i).comp ((continuous_apply 1).comp continuous_subtype_val)
    · exact (continuous_apply i).comp ((continuous_apply 0).comp continuous_subtype_val)

private theorem continuous_fromParameters (n : ℕ) : Continuous (@fromParameters n) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun k => continuous_pi fun i => Continuous.mul ?_ ?_
  · refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous (fun p : ↥(parameterSet n) => 1 - ∑ j, p.val.1 j)
      fun_prop
    · change Continuous (fun p : ↥(parameterSet n) => p.val.1 j)
      fun_prop
  · change Continuous (fun p : ↥(parameterSet n) => p.val.2 i ^ k)
    fun_prop

private noncomputable def parameterHomeomorph (n : ℕ) : Moments n ≃ₜ ↥(parameterSet n) where
  toFun := toParameters
  invFun := fromParameters
  left_inv := from_to
  right_inv := to_from
  continuous_toFun := continuous_toParameters n
  continuous_invFun := continuous_fromParameters n

private noncomputable def modelHomeomorph (n : ℕ) : Parameters n ≃ₜ Model n :=
  let e : Fin n ⊕ Fin (n + 1) ≃ Fin (2 * n + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  (Homeomorph.sumPiEquivProdPi (Fin n) (Fin (n + 1)) (fun _ => ℝ)).symm.trans
    ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) e).trans (PiLp.homeomorph 2 _).symm)

private theorem moments_nonempty (n : ℕ) : Nonempty (Moments n) := by
  let c : ℝ := (↑(n + 1) : ℝ)⁻¹
  have h : (0 : ℝ) < ↑(n + 1) := by positivity
  refine ⟨⟨fun k _ => c * (0 : ℝ) ^ k, fun _ => c, fun _ => 0, ?_, ?_, fun _ _ => rfl⟩⟩
  · simpa [c, nsmul_eq_mul] using mul_inv_cancel₀ h.ne'
  · exact fun _ => inv_pos.mpr h

end OMA.MomentMatrixProof

open OMA.MomentMatrixProof OMA.S_mo_472282 in
theorem OMA.solution : type_of% @OMA.S_mo_472282.main := by
  intro n
  let _ := moments_nonempty n
  have h := (modelHomeomorph n).isOpenEmbedding.comp
    ((isOpen_parameterSet n).isOpenEmbedding_subtypeVal.comp
      (parameterHomeomorph n).isOpenEmbedding)
  exact ⟨h.singletonChartedSpace, h.isManifold_singleton⟩
