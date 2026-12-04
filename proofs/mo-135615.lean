import OMAStatements.S_mo_135615
open OMA.S_mo_135615
open MeasureTheory

private lemma shift_mean_aux (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : MemLp (fun x : ℝ => x) 2 μ) (a : ℝ) :
    mean (shift a μ) = mean μ + a := by
  let f : ℝ → ℝ := fun x => x + a
  have hf : Measurable f := by fun_prop
  have hi : Integrable (fun x : ℝ => x) μ := h.integrable (by norm_num)
  have hc : Integrable (fun _ : ℝ => a) μ := integrable_const a
  calc
    mean (shift a μ) = ∫ x, x + a ∂μ :=
      integral_map hf.aemeasurable measurable_id.aestronglyMeasurable
    _ = mean μ + a := by
      rw [integral_add hi hc, integral_const]
      simp [mean]

private lemma shift_p2_aux (μ : Measure ℝ) (h : P2 μ) (a : ℝ) : P2 (shift a μ) := by
  let : IsProbabilityMeasure μ := h.1
  let f : ℝ → ℝ := fun x => x + a
  have hf : Measurable f := by fun_prop
  constructor
  · exact ⟨by rw [shift, Measure.map_apply hf MeasurableSet.univ]; simp⟩
  · unfold shift
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hf.aemeasurable).2
      (h.2.add (memLp_const a))

private lemma shift_shift_aux (μ : Measure ℝ) (a b : ℝ) :
    shift b (shift a μ) = shift (a + b) μ := by
  unfold shift
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [add_assoc]

private lemma shift_zero_aux (μ : Measure ℝ) : shift 0 μ = μ := by
  simp [shift]

theorem OMA.solution : type_of% @OMA.S_mo_135615.main := by
  constructor
  · intro μ h
    let : IsProbabilityMeasure μ := h.1
    have hm (a : ℝ) := shift_mean_aux μ h.2 a
    have hp (a : ℝ) := shift_p2_aux μ h a
    have hfm : mean (feedback μ) = mean μ + mean μ := hm (mean μ)
    refine ⟨hp _, ?_, ?_, ?_⟩
    · intro a
      rw [hm]
      constructor <;> intro ha <;> linarith
    · rw [hfm, feedback, shift_shift_aux]
      have he : mean μ + (-(mean μ + mean μ) / 2) = 0 := by ring
      rw [he, shift_zero_aux]
    · rw [feedback, hm, shift_shift_aux]
      have he : -(mean μ) / 2 + (mean μ + -(mean μ) / 2) = 0 := by ring
      rw [he, shift_zero_aux]
  · intro Ω _ P _ X V hX hV hXm hVm
    have hXi : Integrable X P := hXm.integrable (by norm_num)
    have hVi : Integrable V P := hVm.integrable (by norm_num)
    have he (t : ℝ) :
        mean (P.map (fun ω => X ω + t * V ω)) =
          (∫ ω, X ω ∂P) + t * (∫ ω, V ω ∂P) := by
      have ht : Measurable (fun ω => X ω + t * V ω) := by fun_prop
      calc
        mean (P.map (fun ω => X ω + t * V ω)) = ∫ ω, X ω + t * V ω ∂P :=
          integral_map ht.aemeasurable measurable_id.aestronglyMeasurable
        _ = _ := by
          rw [integral_add hXi (hVi.const_mul t), integral_const_mul]
    simp_rw [he]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (∫ ω, V ω ∂P)).const_add (∫ ω, X ω ∂P))
