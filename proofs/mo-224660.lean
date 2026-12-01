import OMAStatements.S_mo_224660

open scoped Interval
open OMA.S_mo_224660 (V)

theorem OMA.solution : type_of% @OMA.S_mo_224660.main := by
  intro n A F G b N X v hA hb hN hN0 hF hG hF0 hG0 hFG
  let forcing : ℝ → V n := fun s => G s (A s (N s) + b s)
  let integral : ℝ → V n := fun t => ∫ s in (0 : ℝ)..t, forcing s
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have hforcing : Continuous forcing := hGcont.clm_apply ((hA.clm_apply hN).add hb)
  constructor
  · rintro ⟨hX0, hX⟩ t
    have hderiv (s : ℝ) :
        HasDerivAt (fun r => G r (X r - N r)) (forcing s) s := by
      refine ((hG s).clm_apply (hX s)).congr_deriv ?_
      simp only [forcing, ContinuousLinearMap.comp_apply, neg_apply,
        map_sub, map_add]
      abel
    have hinit : G 0 (X 0 - N 0) = v := by simp [hX0, hN0, hG0]
    have hint : integral t = G t (X t - N t) - v := by
      rw [← hinit]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (hforcing.intervalIntegrable _ _)
    have hcoord : G t (X t - N t) = v + integral t := by
      rw [hint]
      abel
    change X t = N t + F t (v + integral t)
    rw [← hcoord, hFG]
    abel
  · intro hX
    change ∀ t, X t = N t + F t (v + integral t) at hX
    refine ⟨?_, fun t => ?_⟩
    · simpa [integral, hN0, hF0] using hX 0
    have hsub : (fun s => X s - N s) = fun s => F s (v + integral s) := by
      funext s
      rw [hX s]
      abel
    have hint : HasDerivAt integral (forcing t) t :=
      intervalIntegral.integral_hasDerivAt_right (hforcing.intervalIntegrable _ _)
        hforcing.stronglyMeasurable.stronglyMeasurableAtFilter hforcing.continuousAt
    have hsum : HasDerivAt (fun s => v + integral s) (forcing t) t := hint.const_add v
    rw [hsub]
    refine ((hF t).clm_apply hsum).congr_deriv ?_
    simp only [forcing, ContinuousLinearMap.comp_apply, hFG, hX t, map_add]
    abel
