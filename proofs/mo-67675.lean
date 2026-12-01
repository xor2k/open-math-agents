import OMAStatements.S_mo_67675

open MeasureTheory ProbabilityTheory OMA.S_mo_67675

theorem OMA.solution : type_of% @OMA.S_mo_67675.main := by
  intro C hC
  constructor
  · rintro ⟨F, hF, hLaw⟩
    refine ⟨fun i x ↦ F x i, measurable_pi_iff.mp hF, ?_⟩
    intro μ hμ
    have : IsProbabilityMeasure μ := hC μ hμ
    have hMarginal (i : ℕ) : μ.map (fun x ↦ F x i) = fairCoin := by
      calc
        μ.map (fun x ↦ F x i) = (μ.map F).map (fun x ↦ x i) :=
          (Measure.map_map (measurable_pi_apply i) hF).symm
        _ = fairCoin := by rw [hLaw μ hμ, cantorLebesgue, Measure.infinitePi_map_eval]
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_pi_iff.mp hF)).2 ?_,
      hMarginal⟩
    change μ.map F = Measure.infinitePi (fun i ↦ μ.map (fun x ↦ F x i))
    simpa only [hMarginal, cantorLebesgue] using hLaw μ hμ
  · rintro ⟨B, hB, hLaw⟩
    refine ⟨fun x i ↦ B i x, measurable_pi_iff.mpr hB, ?_⟩
    intro μ hμ
    obtain ⟨hIndep, hMarginal⟩ := hLaw μ hμ
    rw [hIndep.map_fun_eq_infinitePi_map hB]
    simp only [hMarginal, cantorLebesgue]
