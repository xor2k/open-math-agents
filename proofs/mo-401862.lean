import OMAStatements.S_mo_401862

open Matrix MeasureTheory ProbabilityTheory OMA.S_mo_401862

-- adapted from `unitPhase_norm` in proofs/oeis-a160089.lean
private theorem normSq_det_phaseMatrix {n : ℕ} (θ : Fin n → ℝ) :
    Complex.normSq (phaseMatrix θ).det = 1 := by
  rw [phaseMatrix, Matrix.det_diagonal, Complex.normSq_eq_norm_sq, norm_prod]
  simp only [Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one, one_pow]

/-- The diagonal phases have unit modulus, so the Gram determinant factors pointwise. -/
private theorem gramDeterminant_eq {n : ℕ} (A C : Fin n → Fin n → ℂ) (θ : Fin n → ℝ) :
    gramDeterminant A C θ = determinantMagnitude A * determinantMagnitude C := by
  unfold gramDeterminant determinantMagnitude
  dsimp only
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re]
  simp only [Matrix.det_mul, Complex.normSq_mul, normSq_det_phaseMatrix, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_401862.main := by
  intro n Ω _ μ _ A C θ hA hC a c mul
  have hMagnitude : Measurable (determinantMagnitude (n := n)) := by
    have hDet : Continuous (fun M : Fin n → Fin n → ℂ => (Matrix.of M).det) :=
      (continuous_id : Continuous (id : Matrix (Fin n) (Fin n) ℂ → _)).matrix_det
    exact (Complex.continuous_normSq.comp hDet).measurable
  have ha : Measurable a := hMagnitude.comp hA
  have hc : Measurable c := hMagnitude.comp hC
  have hmul : Measurable mul := measurable_fst.mul measurable_snd
  have hPointwise : (fun ω => gramDeterminant (A ω) (C ω) (θ ω)) =
      mul ∘ (fun ω => (a ω, c ω)) :=
    funext fun ω => gramDeterminant_eq (A ω) (C ω) (θ ω)
  have hLaw : Measure.map (fun ω => gramDeterminant (A ω) (C ω) (θ ω)) μ =
      Measure.map mul (Measure.map (fun ω => (a ω, c ω)) μ) := by
    rw [hPointwise, Measure.map_map hmul (ha.prodMk hc)]
  refine ⟨hLaw, fun hIndep => ?_⟩
  have hIndep' : IndepFun a c μ := hIndep.comp hMagnitude hMagnitude
  rw [hLaw, hIndep'.map_prod_eq_prod_map_map ha.aemeasurable hc.aemeasurable]
