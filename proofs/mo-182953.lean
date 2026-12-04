import OMAStatements.S_mo_182953

open OMA.S_mo_182953
open MeasureTheory
open scoped Matrix.Norms.Elementwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182953.main) := by
  classical
  intro h
  letI : IsTopologicalGroup PUnit.{1} :=
    { continuous_mul := by
        change Continuous (fun _ : PUnit.{1} × PUnit.{1} => PUnit.unit)
        exact continuous_const
      continuous_inv := by
        change Continuous (fun _ : PUnit.{1} => PUnit.unit)
        exact continuous_const }
  letI : MeasurableSpace PUnit.{1} := borel PUnit.{1}
  letI : BorelSpace PUnit.{1} := ⟨rfl⟩
  letI : MulAction PUnit.{1} SphereTwo :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul PUnit.{1} SphereTwo := ⟨continuous_snd⟩
  let μ : Measure PUnit.{1} :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts PUnit.{1})
  have hμ : μ.IsHaarMeasure := by
    dsimp only [μ]
    infer_instance
  have hmass : μ Set.univ = 1 := by
    simpa only [μ, TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self
        (K₀ := (⊤ : TopologicalSpace.PositiveCompacts PUnit.{1})))
  let ρ : PUnit.{1} →* Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => (one_mul (1 : Matrix (Fin 1) (Fin 1) ℂ)).symm }
  have hcontinuous : Continuous ρ := by
    change Continuous (fun _ : PUnit.{1} => (1 : Matrix (Fin 1) (Fin 1) ℂ))
    exact continuous_const
  have hunitary : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin 1) ℂ :=
    fun _ => one_mem (Matrix.unitaryGroup (Fin 1) ℂ)
  have hsub (W : Submodule ℂ (Fin 1 → ℂ)) : W = ⊥ ∨ W = ⊤ := by
    by_cases hw : ∃ v ∈ W, v 0 ≠ 0
    · obtain ⟨v, hv, hv0⟩ := hw
      right
      apply top_unique
      intro w _
      have heq : (w 0 / v 0) • v = w := by
        funext i
        rw [Fin.eq_zero i]
        change w 0 / v 0 * v 0 = w 0
        exact div_mul_cancel₀ _ hv0
      rw [← heq]
      exact W.smul_mem _ hv
    · left
      apply bot_unique
      intro v hv
      have hv0 : v 0 = 0 := by
        by_contra hn
        exact hw ⟨v, hv, hn⟩
      rw [Submodule.mem_bot]
      funext i
      rw [Fin.eq_zero i]
      exact hv0
  let f : C(SphereTwo, Matrix (Fin 1) (Fin 1) ℂ) := ContinuousMap.const _ 1
  obtain ⟨x, hx⟩ :=
    h PUnit.{1} μ hμ 1 ρ Nat.zero_lt_one hcontinuous hunitary
      (fun W _ => hsub W) f
  have havg : (∫ _ : PUnit.{1}, (1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 ∂μ) = 1 := by
    simp only [mul_one, integral_const, Measure.real, hmass, ENNReal.toReal_one, one_smul]
  change ¬ IsUnit (∫ _ : PUnit.{1}, (1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 ∂μ) at hx
  rw [havg] at hx
  exact hx isUnit_one
