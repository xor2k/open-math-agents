import OMAStatements.S_mo_93931

open OMA.S_mo_93931
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_93931.main := by
  intro ε hε p r hr hp
  have hhalf : 0 < ε / 2 := by linarith
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have hb := (tendsto_atTop.1 hs) (b / (ε / 2))
    have hεr : ∀ᶠ n in atTop, ε / 2 < r n :=
      hr.eventually (Ioi_mem_nhds (by linarith : ε / 2 < ε))
    filter_upwards [hb, hεr] with n hn hnr
    exact ((div_le_iff₀ hhalf).mp hn).trans
      (mul_le_mul_of_nonneg_left hnr.le (Real.sqrt_nonneg _))
  have hneg : Tendsto (fun n : ℕ => -(Real.sqrt (n : ℝ)) * r n) atTop atBot := by
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hprod
  exact (Real.tendsto_exp_atBot.comp hneg).congr' (hp.mono fun _ h => h.symm)
