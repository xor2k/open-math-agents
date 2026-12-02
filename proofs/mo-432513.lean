import OMAStatements.S_mo_432513

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hIndep hMeas hMap times b
  let S : Set (ℕ → ℝ) := {f | ∀ t ∈ times, b t < f t}
  have hS : MeasurableSet S := by
    have : S = ⋂ t ∈ times, (fun f : ℕ → ℝ => f t) ⁻¹' Set.Ioi (b t) := by
      ext f
      simp [S]
    rw [this]
    exact Finset.measurableSet_biInter times fun t _ =>
      (measurable_pi_apply t) measurableSet_Ioi
  have hSet : {ω | ∀ t ∈ times, b t < Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (M + 1) => X i ω t)} = ⋂ i : Fin (M + 1), X i ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, S]
    constructor
    · intro h i t ht
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mp (h t ht) i (Finset.mem_univ i)
    · intro h t ht
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => h i t ht
  rw [hSet]
  have hProd : μ (⋂ i : Fin (M + 1), X i ⁻¹' S) = ∏ i : Fin (M + 1), μ (X i ⁻¹' S) :=
    hIndep.meas_iInter (fun i => ⟨S, hS, rfl⟩)
  rw [hProd]
  have hEq : ∀ i : Fin (M + 1), μ (X i ⁻¹' S) = μ (X 0 ⁻¹' S) := by
    intro i
    rw [← Measure.map_apply (hMeas i) hS, hMap i, Measure.map_apply (hMeas 0) hS]
  simp_rw [hEq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl
