import OMAStatements.S_mo_362481

open OMA.S_mo_362481
open ProbabilityTheory MeasureTheory
open scoped NNReal

noncomputable def mo362481Map (x : ℝ) : ℝ := if x = 0 then 0 else Real.pi / 2

lemma mo362481Map_measurable : Measurable mo362481Map := by
  unfold mo362481Map
  exact measurable_const.piecewise (isClosed_singleton (X := ℝ) (x := 0)).measurableSet measurable_const

lemma mo362481Map_idem (x : ℝ) : mo362481Map (mo362481Map x) = mo362481Map x := by
  have hp : Real.pi / 2 ≠ 0 := by positivity
  by_cases hx : x = 0 <;> simp [mo362481Map, hx, hp]

noncomputable def mo362481Kernel (t : ℝ≥0) : Kernel ℝ ℝ := by
  classical
  exact if t = 0 then Kernel.id else Kernel.deterministic mo362481Map mo362481Map_measurable

lemma mo362481Kernel_markov (t : ℝ≥0) : IsMarkovKernel (mo362481Kernel t) := by
  classical
  by_cases ht : t = 0 <;> simp [mo362481Kernel, ht] <;> infer_instance

lemma mo362481Kernel_comp (s t : ℝ≥0) :
    mo362481Kernel (s+t) = (mo362481Kernel s).comp (mo362481Kernel t) := by
  classical
  by_cases hs : s = 0
  · subst s
    simp [mo362481Kernel]
  by_cases ht : t = 0
  · subst t
    simp [mo362481Kernel]
  have hst : s + t ≠ 0 := by positivity
  simp only [mo362481Kernel, hs, ht, hst, if_false]
  ext x E hE
  rw [Kernel.comp_apply' _ _ _ hE]
  rw [Kernel.deterministic_apply]
  rw [lintegral_dirac']
  · rw [Kernel.deterministic_apply, mo362481Map_idem]
  · exact Kernel.measurable_coe _ hE

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362481.main) := by
  intro h
  have hd := h mo362481Kernel mo362481Kernel_markov (by simp [mo362481Kernel])
    mo362481Kernel_comp Real.sin ⟨1, Real.abs_sin_le_one⟩
    ⟨1, Real.lipschitzWith_sin⟩ Real.differentiable_sin 1 zero_lt_one
  have he (x : ℝ) : (∫ y, Real.sin y ∂(mo362481Kernel 1 x)) = Real.sin (mo362481Map x) := by
    simp [mo362481Kernel, Kernel.deterministic_apply]
  have hc : ContinuousAt (fun x => Real.sin (mo362481Map x)) 0 := by
    simpa only [he] using (hd 0).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  have hx : 0 < δ / 2 := by positivity
  have hh := hclose (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith)
  simpa [mo362481Map, ne_of_gt hx, Real.dist_eq] using hh
