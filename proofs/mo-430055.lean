import OMAStatements.S_mo_430055

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private noncomputable def uniformBool : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private instance : IsProbabilityMeasure uniformBool := by
  constructor
  simp [uniformBool]
  rw [← mul_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma integral_uniformBool (f : Bool → ℝ) :
    (∫ x, f x ∂uniformBool) = (f false + f true) / 2 := by
  rw [uniformBool, integral_smul_measure,
    integral_add_measure (integrable_dirac (by finiteness))
      (integrable_dirac (by finiteness))]
  simp [ENNReal.toReal_inv, div_eq_inv_mul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430055.main) := by
  intro h
  let P := Kernel.deterministic Bool.not (measurable_of_finite _)
  let flipPair : Bool × Bool → Bool × Bool := fun (x, y) => (!x, !y)
  let P' := Kernel.deterministic flipPair (measurable_of_finite _)
  have hP : ∀ x, P x = Measure.dirac (!x) := Kernel.deterministic_apply _
  have hP' : ∀ z, P' z = Measure.dirac (flipPair z) := Kernel.deterministic_apply _
  have hInvariant : P.Invariant uniformBool := by
    change uniformBool.bind (fun x => P x) = uniformBool
    simp_rw [hP]
    rw [Measure.bind_dirac_eq_map uniformBool (measurable_of_finite _)]
    simp [uniformBool, Measure.map_smul, Measure.map_add, add_comm,
      measurable_of_finite]
  have hProd : ∀ x y, P' (x, y) = (P x).prod (P y) := by
    intro x y
    rw [hP', hP, hP, Measure.dirac_prod_dirac]
  have hGap : OMA.S_mo_430055.PosRightGap uniformBool P := by
    refine ⟨-1, by norm_num, ?_⟩
    intro f _hf hMean
    rw [integral_uniformBool] at hMean
    have hSum : f false + f true = 0 := by linarith
    simp only [hP, integral_dirac, integral_uniformBool, Bool.not_false, Bool.not_true]
    nlinarith [sq_nonneg (f false + f true)]
  obtain ⟨c, hc, hBound⟩ := h Bool uniformBool P P' hInvariant hProd hGap
  let sign : Bool → ℝ := fun x => if x then 1 else -1
  let F : Bool × Bool → ℝ := fun z => sign z.1 * sign z.2
  have hNorm (z : Bool × Bool) : F z ^ 2 = 1 := by
    rcases z with ⟨x, y⟩
    cases x <;> cases y <;> norm_num [F, sign]
  have hMem : MemLp F 2 (uniformBool.prod uniformBool) := by
    apply MemLp.of_bound (measurable_of_finite F).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (F z), hNorm z]
  have hZero : (∫ z, F z ∂(uniformBool.prod uniformBool)) = 0 := by
    change (∫ z, sign z.1 * sign z.2 ∂(uniformBool.prod uniformBool)) = 0
    rw [integral_prod_mul, integral_uniformBool]
    norm_num [sign]
  have hFlip (z : Bool × Bool) : F (flipPair z) = F z := by
    rcases z with ⟨x, y⟩
    cases x <;> cases y <;> norm_num [flipPair, F, sign]
  have hOne : (∫ z, F z ^ 2 ∂(uniformBool.prod uniformBool)) = 1 := by simp [hNorm]
  have hLe := hBound F hMem hZero
  simp only [hP', integral_dirac, hFlip, ← pow_two, hOne, mul_one] at hLe
  exact (not_le_of_gt hc) hLe
