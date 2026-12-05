import OMAStatements.S_mo_402113

open OMA.S_mo_402113

theorem OMA.solution : type_of% @OMA.S_mo_402113.main := by
  intro E _ _ f p c₁ c₂ N₁ N₂ G₁ G₂ a₁ a₂ hf hp₁ hp₂ hc₁ hc₂ hn₁ hn₂ hG₁ hG₂
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have hdf := (hd.differentiableAt (by norm_num)).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ f p :=
    hf.isSymmSndFDerivAt (by simp)
  have hflux (c N : ℝ → E) (G : ℝ → ℝ) (v a : E)
      (hp : c 0 = p) (hc : HasDerivWithinAt c v (Set.Iic 0) 0)
      (hn : HasDerivWithinAt N a (Set.Iic 0) 0)
      (hG : ∀ t ∈ Set.Iic 0, G t = fderiv ℝ f (c t) (N t)) :
      derivWithin G (Set.Iic 0) 0 - fderiv ℝ f p a =
        fderiv ℝ (fderiv ℝ f) p v (N 0) := by
    have hc' : HasDerivWithinAt (fun t => fderiv ℝ f (c t))
        (fderiv ℝ (fderiv ℝ f) p v) (Set.Iic 0) 0 :=
      HasFDerivAt.comp_hasDerivWithinAt 0 (by rw [hp]; exact hdf) hc
    have hG' := (hc'.clm_apply hn).congr hG (hG 0 (by simp))
    rw [hG'.derivWithin (uniqueDiffWithinAt_Iic 0), hp, add_sub_cancel_right]
  rw [hflux c₁ N₁ G₁ (N₂ 0) a₁ hp₁ hc₁ hn₁ hG₁,
    hflux c₂ N₂ G₂ (N₁ 0) a₂ hp₂ hc₂ hn₂ hG₂]
  exact hs (N₂ 0) (N₁ 0)
