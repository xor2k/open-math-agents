import OMAStatements.S_mo_395085

open Filter OMA.S_mo_395085
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_395085.main := by
  intro z hz _
  rintro ⟨S, M, hM, _⟩
  let σ : Equiv.Perm (Fin 1) := Equiv.refl _
  have hcutoff (a : ℝ) (ha : 0 < a) :
      cutoff a z σ 0 1 = Real.log z - Real.log a := by
    calc
      cutoff a z σ 0 1 = ∫ t : ℝ in a..z, 1 / t := by
        simp [cutoff, simplex, List.ofFn_succ, σ, kernel]
      _ = Real.log z - Real.log a := by
        rw [integral_one_div_of_pos ha hz, Real.log_div hz.ne' ha.ne']
  have hlim := hM 0 σ 0 1
  have hlog : Tendsto Real.log (𝓝[>] (0 : ℝ)) (𝓝 (Real.log z - M 0 σ 0 1)) := by
    refine (tendsto_const_nhds.sub hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [hcutoff a ha, sub_sub_cancel]
  exact not_tendsto_atBot_of_tendsto_nhds hlog Real.tendsto_log_nhdsGT_zero
