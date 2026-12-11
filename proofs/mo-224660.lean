import OMAStatements.S_mo_224660

open OMA.S_mo_224660

theorem OMA.solution : type_of% @OMA.S_mo_224660.main := by
  intro n A F G b N X v hA hb hN hN0 hF hG hF0 hG0 hFG
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  set g : ℝ → V n := fun s => G s (A s (N s) + b s) with hg_def
  have hgc : Continuous g := hGc.clm_apply ((hA.clm_apply hN).add hb)
  constructor
  · rintro ⟨hX0, hX⟩ t
    have hZ : ∀ s, HasDerivAt (fun s => G s (X s - N s)) (g s) s := by
      intro s
      have := (hG s).clm_apply (hX s)
      refine this.congr_deriv ?_
      simp only [hg_def, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
        map_add, map_sub]
      abel
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hZ s) (hgc.intervalIntegrable _ _)
    rw [hint, hX0, hN0, hG0]
    simp [hFG]
  · intro hX
    refine ⟨?_, fun t => ?_⟩
    · rw [hX 0]
      simp [hN0, hF0]
    · have hu : HasDerivAt (fun t => v + ∫ s in (0:ℝ)..t, g s) (g t) t :=
        (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add v
      have h2 := (hF t).clm_apply hu
      have heq : (fun s => X s - N s) = fun s => F s (v + ∫ x in (0:ℝ)..s, g x) := by
        funext s
        rw [hX s]
        abel
      rw [heq]
      refine h2.congr_deriv ?_
      rw [hX t]
      simp only [hg_def, ContinuousLinearMap.comp_apply, hFG, map_add]
      abel
