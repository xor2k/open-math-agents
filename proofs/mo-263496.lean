import OMAStatements.S_mo_263496

open MeasureTheory Filter Topology Set
open OMA.S_mo_263496 (exponent exit)

/-- Deterministic unit drift exits the half-line continuously. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263496.main) := by
  intro h
  let P : Measure PUnit := Measure.dirac PUnit.unit
  have : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  let X : ℝ → PUnit → ℝ := fun t _ => t
  have hpaths : ∀ᵐ ω ∂P,
      (∀ t ≥ 0, ContinuousWithinAt (fun s => X s ω) (Ici t) t) ∧
        ∀ t > 0, ∃ y, Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 y) := by
    refine ae_of_all _ fun ω => ⟨fun t _ => ?_, fun t _ => ⟨t, ?_⟩⟩
    · exact continuous_id.continuousWithinAt
    · exact continuous_id.continuousWithinAt
  have hchar (n : ℕ) (t : Fin (n + 1) → ℝ) (u : Fin n → ℝ) :
      (∫ ω, Complex.exp (∑ i, Complex.I *
        (inner ℝ (u i) (X (t i.succ) ω - X (t i.castSucc) ω) : ℝ)) ∂P) =
        Complex.exp (∑ i, ((t i.succ - t i.castSucc : ℝ) : ℂ) *
          exponent (1 : ℝ) 0 (u i)) := by
    simp only [X, integral_const, probReal_univ, one_smul, exponent, integral_zero_measure,
      add_zero, RCLike.inner_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show (starRingEnd ℝ) (u i) = u i from rfl, one_mul, Complex.ofReal_mul]
    ring
  have hzero := h ℝ PUnit P (Iio (1 : ℝ)) isOpen_Iio isConnected_Iio 0
    (show (0 : ℝ) < 1 from zero_lt_one) X (fun t _ => measurable_const) (ae_of_all _ fun _ => rfl)
    hpaths 1 0 (by simp) (by simp) (fun n t _ _ u => hchar n t u)
  have hexit (ω : PUnit) : exit (Iio (1 : ℝ)) X ω = 1 := by
    have htimes : {t : ℝ | 0 < t ∧ X t ω ∉ Iio (1 : ℝ)} = Ici 1 := by
      ext t
      simp only [X, mem_ofPred_eq, mem_Iio, not_lt, mem_Ici]
      exact ⟨And.right, fun ht => ⟨zero_lt_one.trans_le ht, ht⟩⟩
    rw [exit, htimes, csInf_Ici]
  have hevent : {ω | (∃ s > 0, X s ω ∉ Iio (1 : ℝ)) ∧
      0 < exit (Iio (1 : ℝ)) X ω ∧ ∃ y ∈ frontier (Iio (1 : ℝ)),
        Tendsto (fun s => X s ω) (𝓝[<] (exit (Iio (1 : ℝ)) X ω)) (𝓝 y)} = univ := by
    refine eq_univ_of_forall fun ω => ?_
    exact ⟨⟨1, zero_lt_one, by simp [X]⟩, by rw [hexit]; exact zero_lt_one,
      ⟨1, by simp, by rw [hexit]; exact continuous_id.continuousWithinAt⟩⟩
  rw [hevent, measure_univ] at hzero
  exact one_ne_zero hzero
