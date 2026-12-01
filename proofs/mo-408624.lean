import OMAStatements.S_mo_408624

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcarrier
  dsimp only
  constructor
  · intro S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · have hsum : Measurable (fun z : Fin n → ℝ => ∑ i, theta i * z i) :=
      Finset.measurable_fun_sum _ fun i _ => by
        have hcoord : Measurable (fun z : Fin n → ℝ => z i) := measurable_pi_apply i
        exact hcoord.const_mul (theta i)
    have htilt : Measurable (S_mo_408624.tilt theta psi) :=
      (Real.continuous_exp.measurable.comp (hsum.sub_const psi)).ennreal_ofReal
    have hbase : Measurable (fun x => ENNReal.ofReal (Real.exp (carrier x))) :=
      (Real.continuous_exp.measurable.comp hcarrier).ennreal_ofReal
    have hfactor :
        (fun x => ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi))) =
          (fun x => ENNReal.ofReal (Real.exp (carrier x))) * (S_mo_408624.tilt theta psi ∘ stat) := by
      funext x
      simp only [Pi.mul_apply, Function.comp_apply, S_mo_408624.tilt]
      rw [add_comm _ (carrier x), add_sub_assoc, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hfactor, withDensity_mul dx hbase (htilt.comp hstat)]
    ext1 S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS), withDensity_apply _ hS,
      setLIntegral_map hS htilt hstat]
    rfl
