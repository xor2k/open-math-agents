import OMAStatements.S_arxiv_2207_02319

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_02319.main := by
  intro Y _ _ ν η₁ η₂ ψ hη₁ hη₂ hψ hEq
  have hGraph : Measurable (fun t ↦ (t, ψ t)) := measurable_id.prodMk hψ
  constructor
  · apply Measure.support_subset_of_isClosed isClosed_closure
    change Measure.map (fun t ↦ (t, ψ t)) ν
      (closure (range fun t ↦ (t, ψ t)))ᶜ = 0
    rw [Measure.map_apply hGraph isClosed_closure.isOpen_compl.measurableSet]
    have hEmpty : (fun t ↦ (t, ψ t)) ⁻¹' (closure (range fun t ↦ (t, ψ t)))ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht ↦ ht (subset_closure (mem_range_self t))
    rw [hEmpty, measure_empty]
  · apply closure_minimal _ (isClosed_eq (hη₁.comp continuous_fst) (hη₂.comp continuous_snd))
    rintro _ ⟨t, rfl⟩
    exact hEq t
