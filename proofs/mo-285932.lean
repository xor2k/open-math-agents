import OMAStatements.S_mo_285932

open MeasureTheory ProbabilityTheory

-- A Bernoulli variable is the indicator of its event of equaling one.
-- adapted from `core` in proofs/mo-302955.lean
private lemma bernoulli_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (h01 : ∀ ω, f ω = 0 ∨ f ω = 1) :
    Integrable f P ∧ (∫ ω, f ω ∂P) = P.real (f ⁻¹' {1}) := by
  have hs := hf (measurableSet_singleton (1 : ℝ))
  have hindicator : f = (f ⁻¹' {1}).indicator 1 := by
    funext ω
    rcases h01 ω with h | h <;> simp [h]
  constructor
  · rw [hindicator]
    exact (integrable_const (1 : ℝ)).indicator hs
  · conv_lhs => rw [hindicator]
    exact integral_indicator_one hs

theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  classical
  intro Ω _ P _ n k _ hk _ X Y hXm hYm hX01 hY01 hXp hYp hindep
  have hp : 0 ≤ (1 : ℝ) / k := by positivity
  have hX (i : ZMod n) : Integrable (X i) P ∧ (∫ ω, X i ω ∂P) = 1 / k := by
    simpa only [Measure.real, hXp i, ENNReal.toReal_ofReal hp] using
      bernoulli_mean (P := P) (hXm i) (hX01 i)
  have hY (i : ZMod n) : Integrable (Y i) P ∧ (∫ ω, Y i ω ∂P) = 1 / k := by
    simpa only [Measure.real, hYp i, ENNReal.toReal_ofReal hp] using
      bernoulli_mean (P := P) (hYm i) (hY01 i)
  have hXY (i j : ZMod n) : IndepFun (X i) (Y j) P :=
    hindep.indepFun (i := Sum.inl i) (j := Sum.inr j) (by simp)
  have hprod (i : ZMod n) (j : ℕ) :
      Integrable (fun ω => X i ω * Y (i + (j : ZMod n)) ω) P :=
    (hXY i _).integrable_mul (hX i).1 (hY _).1
  -- Each row has mean one over k, since its k products each have mean one over k squared.
  have hrow (i : ZMod n) :
      (∫ ω, ∑ j ∈ Finset.range k, X i ω * Y (i + (j : ZMod n)) ω ∂P) = 1 / k := by
    rw [integral_finsetSum _ (fun j _ => hprod i j)]
    simp_rw [(hXY i _).integral_fun_mul_eq_mul_integral
      (hXm i).aestronglyMeasurable (hYm _).aestronglyMeasurable, (hX i).2]
    simp_rw [(hY _).2]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j))]
  simp only [hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring
