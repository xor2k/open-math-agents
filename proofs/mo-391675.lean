import OMAStatements.S_mo_391675
open OMA.S_mo_391675
open Set

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma oma_weakDual_eval_continuous (x : E) :
    Continuous (fun f : WeakDual ℝ E => f x) :=
  (WeakBilin.eval (topDualPairing ℝ E) x).continuous

lemma oma_weakDual_eval_representation (L : WeakDual ℝ E →L[ℝ] ℝ) :
    ∃ x : E, ∀ f : WeakDual ℝ E, L f = f x := by
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) L
  refine ⟨x, fun f => ?_⟩
  exact (DFunLike.congr_fun hx f).symm

lemma oma_weakDual_mem_dualBall (f : WeakDual ℝ E) :
    f ∈ dualBall E ↔ ‖WeakDual.toStrongDual f‖ ≤ 1 := by
  change WeakDual.toStrongDual f ∈ Metric.closedBall 0 1 ↔ _
  rw [Metric.mem_closedBall, dist_zero_right]

lemma oma_weakDual_locallyConvex : LocallyConvexSpace ℝ (WeakDual ℝ E) := by
  let F : WeakDual ℝ E →ₗ[ℝ] (E → ℝ) :=
    LinearMap.pi fun x => (WeakBilin.eval (topDualPairing ℝ E) x).toLinearMap
  exact LocallyConvexSpace.induced F

end

theorem OMA.solution : type_of% @OMA.S_mo_391675.main := by
  intro E _ _ M
  classical
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) := oma_weakDual_locallyConvex
  have hclosed : IsClosed (dualBall E) := WeakDual.isClosed_closedBall 0 1
  have hconv : Convex ℝ (dualBall E) :=
    (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage
      WeakDual.toStrongDual.toLinearMap
  constructor
  · constructor
    · intro hdense x hx
      have hzero : IsClosed {f : WeakDual ℝ E | f x = 0} :=
        isClosed_eq (oma_weakDual_eval_continuous x) continuous_const
      have hsubset : (M : Set (WeakDual ℝ E)) ⊆ {f : WeakDual ℝ E | f x = 0} := hx
      obtain ⟨g, _, hgx⟩ := exists_dual_vector'' ℝ x
      have hz := closure_minimal hsubset hzero
        (hdense (WeakDual.toStrongDual.symm g))
      change g x = 0 at hz
      exact norm_eq_zero.mp (hgx.symm.trans hz)
    · intro h p
      by_contra hp
      obtain ⟨L, r, hL, hr⟩ :=
        geometric_hahn_banach_closed_point M.convex.closure isClosed_closure hp
      obtain ⟨x, hx⟩ := oma_weakDual_eval_representation L
      have hvanish (f : WeakDual ℝ E) (hf : f ∈ M) : f x = 0 := by
        rw [← hx]
        by_contra hne
        have hbound := hL (((r + 1) / L f) • f)
          (subset_closure (M.smul_mem _ hf))
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hbound
        linarith
      have hx0 := h x hvanish
      have hL0 := hL 0 (subset_closure M.zero_mem)
      rw [map_zero] at hL0
      have hp0 : L p = 0 := by
        rw [hx, hx0]
        exact map_zero (WeakDual.toStrongDual p)
      rw [hp0] at hr
      exact (lt_asymm hL0) hr
  · constructor
    · intro hclosure x r hr
      obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ x
      let p : WeakDual ℝ E := WeakDual.toStrongDual.symm g
      have hp : p ∈ dualBall E := (oma_weakDual_mem_dualBall p).2 (by simpa [p] using hg)
      have hpx : r < p x := by
        change r < g x
        rw [hgx]
        exact hr
      have hp' : p ∈ closure ((M : Set (WeakDual ℝ E)) ∩ dualBall E) := by
        rw [hclosure]
        exact hp
      obtain ⟨f, hfx, hf⟩ := mem_closure_iff.mp hp'
        {f : WeakDual ℝ E | r < f x}
        (isOpen_lt continuous_const (oma_weakDual_eval_continuous x)) hpx
      exact ⟨f, hf, hfx⟩
    · intro h
      apply le_antisymm (closure_minimal inter_subset_right hclosed)
      intro p hp
      by_contra hn
      obtain ⟨L, r, hL, hr⟩ :=
        geometric_hahn_banach_closed_point (M.convex.inter hconv).closure isClosed_closure hn
      obtain ⟨x, hx⟩ := oma_weakDual_eval_representation L
      have hnorm := (oma_weakDual_mem_dualBall p).1 hp
      have hv : p x ≤ ‖x‖ := calc
        p x ≤ ‖(WeakDual.toStrongDual p) x‖ := le_abs_self _
        _ ≤ ‖WeakDual.toStrongDual p‖ * ‖x‖ := (WeakDual.toStrongDual p).le_opNorm x
        _ ≤ ‖x‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
      rw [hx] at hr
      obtain ⟨f, hf, hfx⟩ := h x r (hr.trans_le hv)
      have hf' := hL f (subset_closure hf)
      rw [hx] at hf'
      exact (lt_asymm hf') hfx
