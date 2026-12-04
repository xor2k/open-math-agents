import OMAStatements.S_mo_230591

open OMA.S_mo_230591

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230591.main) := by
  intro h
  let F : ℝ → ℝ → ℝ := fun t _ => t
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) :=
    contDiff_fst
  have hEmbedding : Topology.IsEmbedding F := by
    have hc : Continuous F := continuous_pi fun _ => continuous_id
    have he : Continuous (fun f : ℝ → ℝ => f 0) := continuous_apply 0
    have hl : Function.LeftInverse (fun f : ℝ → ℝ => f 0) F := fun _ => rfl
    exact hl.isEmbedding he hc
  have hTangent (t : ℝ) : tangent F t = fun _ => 1 := by
    funext x
    simp [tangent, F]
  have hEnergy (s t : ℝ) : energyDensity (tangent F s) (tangent F t) = 0 := by
    funext x
    simp [hTangent, energyDensity]
  have hIntegrable (s t : ℝ) :
      MeasureTheory.Integrable (energyDensity (tangent F s) (tangent F t)) := by
    simp [hEnergy]
  have hNonzero : tangent F 0 ≠ 0 := by
    intro hz
    have hz0 := congrFun hz 0
    simp [hTangent] at hz0
  have hPositive := h F hSmooth hEmbedding hIntegrable 0 hNonzero
  simp [hEnergy] at hPositive
