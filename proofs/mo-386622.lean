import OMAStatements.S_mo_386622
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

open Filter OMA.S_mo_386622
open scoped Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Submodule ℝ E} {U V : ℝ → E →L[ℝ] E} {A B : D →ₗ[ℝ] D}

private theorem orbit_hasDerivAt (hU : IsInvariantGenerator D U A) (x : D) (t : ℝ) :
    HasDerivAt (fun s => U s (x : E)) (U t (A x : E)) t := by
  have h : HasDerivAt (fun s => U s (x : E)) (A x : E) (t - t) := by
    rw [sub_self]
    exact hU.2.2.2 x
  have h' := (U t).hasFDerivAt.comp_hasDerivAt t (h.comp_sub_const t t)
  simpa only [Function.comp_def, ← ContinuousLinearMap.comp_apply, ← hU.2.1,
    ← add_sub_assoc, add_sub_cancel_left] using h'

private theorem observed_commutator
    (hU : IsInvariantGenerator D U A) (hV : IsInvariantGenerator D V B)
    (π : E →L[ℝ] F) {ε : ℝ} (hε : 0 < ε)
    (hcomm : ∀ s t, |s| < ε → |t| < ε → ∀ y, π (U s (V t y)) = π (V t (U s y)))
    (x : D) : π (A (B x) : E) = π (B (A x) : E) := by
  let Q (t : ℝ) : E →L[ℝ] E := t⁻¹ • (V t - ContinuousLinearMap.id ℝ E)
  let S := Metric.ball (0 : ℝ) ε
  have hs : IsOpen S := Metric.isOpen_ball
  have h₀ : (0 : ℝ) ∈ S := Metric.mem_ball_self hε
  have habs {s : ℝ} (h : s ∈ S) : |s| < ε := by
    simpa only [S, Metric.mem_ball, Real.dist_eq, sub_zero] using h
  have hcommQ {s t : ℝ} (hs' : s ∈ S) (ht : t ∈ S) (y : E) :
      π (U s (Q t y)) = π (Q t (U s y)) := by
    simp only [Q, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub,
      hcomm s t (habs hs') (habs ht) y]
  have hQ (y : D) : Tendsto (fun t => Q t (y : E)) (𝓝[≠] 0) (𝓝 (B y : E)) := by
    simpa only [Q, smul_apply, sub_apply, ContinuousLinearMap.id_apply, zero_add, hV.1] using
      (hV.2.2.2 y).tendsto_slope_zero
  -- Contractivity makes the observed quotients converge uniformly in the outer time.
  have huniform (y : D) :
      TendstoUniformlyOn (fun t s => π (U s (Q t (y : E)))) (fun s => π (U s (B y : E)))
        (𝓝[≠] 0) S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hlim : Tendsto (fun t => ‖π‖ * dist (B y : E) (Q t (y : E))) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [dist_self, mul_zero] using
        ((tendsto_const_nhds (x := (B y : E))).dist (hQ y)).const_mul ‖π‖
    filter_upwards [hlim.eventually_lt_const hδ] with t ht s _
    refine lt_of_le_of_lt ?_ ht
    calc
      dist (π (U s (B y : E))) (π (U s (Q t (y : E)))) ≤
          ‖π‖ * dist (U s (B y : E)) (U s (Q t (y : E))) := π.dist_le_opNorm _ _
      _ ≤ ‖π‖ * dist (B y : E) (Q t (y : E)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [dist_eq_norm, ← map_sub] using hU.2.2.1 s ((B y : E) - Q t (y : E))
  -- Local commutation puts the differentiable orbit of x inside the quotient operator.
  have hdiff : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ s ∈ S,
      HasDerivAt (fun r => π (U r (Q t (x : E)))) (π (U s (Q t (A x : E)))) s := by
    have hS : S ∈ 𝓝[≠] (0 : ℝ) := nhdsWithin_le_nhds (hs.mem_nhds h₀)
    filter_upwards [hS] with t ht s hs'
    have h := (π.comp (Q t)).hasFDerivAt.comp_hasDerivAt s (orbit_hasDerivAt hU x s)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (hcommQ hs' ht (A x : E)).symm
    filter_upwards [hs.mem_nhds hs'] with r hr
    exact hcommQ hr ht (x : E)
  have hd : HasDerivAt (fun s => π (U s (B x : E))) (π (U 0 (B (A x) : E))) 0 :=
    hasDerivAt_of_tendstoUniformlyOn hs (huniform (A x)) hdiff
      (fun _ hs' => (huniform x).tendsto_at hs') h₀
  have hd' := π.hasFDerivAt.comp_hasDerivAt 0 (orbit_hasDerivAt hU (B x) 0)
  simpa only [hU.1, ContinuousLinearMap.id_apply] using hd'.unique hd

theorem OMA.solution : type_of% @OMA.S_mo_386622.main := by
  intro E _ _ ι F _ _ D U V A B π hU hV hsep hlocal
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (A (B x) : E) = (B (A x) : E)
  apply sub_eq_zero.mp
  apply hsep
  intro i
  rw [map_sub, sub_eq_zero]
  obtain ⟨ε, hε, hcomm⟩ := hlocal i
  exact observed_commutator hU hV (π i) hε hcomm x
