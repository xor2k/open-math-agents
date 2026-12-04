import OMAStatements.S_mo_328482

open OMA.S_mo_328482

theorem OMA.solution : type_of% @OMA.S_mo_328482.main := by
  intro X _ _ _ f g m hf hsuper _ _ _ _ _
  obtain ⟨K, hK⟩ := hf
  obtain ⟨R, hR⟩ := hsuper ((K : ℝ) + 1)
  have hzero (x : X) : x = 0 := by
    by_contra hx
    let w : X × X := (x, 0)
    have hw : w ≠ 0 := by
      intro he
      exact hx (congrArg Prod.fst he)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let s : ℝ := max 0 (max R (f 0 + 1))
    have hs : 0 ≤ s := le_max_left _ _
    let z : X × X := (s / ‖w‖) • w
    have hz : ‖z‖ = s := by
      dsimp only [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs hwpos.le),
        div_mul_cancel₀ _ hwpos.ne']
    have hRz : R ≤ ‖z‖ := by
      rw [hz]
      exact (le_max_left R (f 0 + 1)).trans (le_max_right 0 _)
    have hfz : f 0 + 1 ≤ ‖z‖ := by
      rw [hz]
      exact (le_max_right R (f 0 + 1)).trans (le_max_right 0 _)
    have hlower := hR z hRz
    have hdist := hK.dist_le_mul z 0
    rw [Real.dist_eq, dist_zero_right] at hdist
    have hupper := (le_abs_self (f z - f 0)).trans hdist
    rw [add_mul, one_mul] at hlower
    linarith
  letI : Subsingleton X := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  refine ⟨inferInstance, 0, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Subsingleton.elim (g x) (g y), dist_self]
  simp
