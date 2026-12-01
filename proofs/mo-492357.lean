import OMAStatements.S_mo_492357
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace OMA.P_mo_492357

private abbrev Path := ℕ → Bool

private noncomputable def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

private noncomputable def coinLaw : Measure Bool := bernoulliMeasure true false half

private instance : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  infer_instance

private noncomputable def P : Measure Path := Measure.infinitePi (fun _ : ℕ => coinLaw)

private instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

private def coord (i : ℕ) : Path → Bool := fun ω => ω i

private abbrev coordinateSpace (i : ℕ) : MeasurableSpace Path :=
  MeasurableSpace.comap (coord i) inferInstance

private lemma coordinateSpace_le (i : ℕ) : coordinateSpace i ≤ (inferInstance : MeasurableSpace Path) :=
  (measurable_pi_apply i).comap_le

private def past : Filtration ℕ (inferInstance : MeasurableSpace Path) where
  seq n := ⨆ i ∈ Set.Iio n, coordinateSpace i
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => coordinateSpace_le i

private def score (b : Bool) : ℝ := if b then 1 else 0

private def increment (i : ℕ) (ω : Path) : ℝ := score (coord i ω)

private noncomputable def walk (n : ℕ) (ω : Path) : ℝ :=
  ∑ i ∈ Finset.range n, increment i ω

private lemma increment_measurable (i : ℕ) :
    Measurable[coordinateSpace i] (increment i) :=
  (measurable_of_countable score).comp (comap_measurable (coord i))

private lemma increment_nonneg (i : ℕ) (ω : Path) : 0 ≤ increment i ω := by
  unfold increment score
  split <;> norm_num

private lemma increment_le_one (i : ℕ) (ω : Path) : increment i ω ≤ 1 := by
  unfold increment score
  split <;> norm_num

private lemma walk_step (n : ℕ) : walk (n + 1) - walk n = increment n := by
  ext ω
  simp [walk, Finset.sum_range_succ]

private lemma walk_integrable (n : ℕ) : Integrable (walk n) P := by
  refine integrable_finsetSum _ fun i _ => Integrable.of_bound
    ((increment_measurable i).mono (coordinateSpace_le i) le_rfl).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (increment_nonneg i ω)]
  exact increment_le_one i ω

private lemma walk_submartingale : Submartingale walk past P := by
  refine submartingale_of_setIntegral_le ?_ walk_integrable ?_
  · intro n
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_sum
    intro i hi
    apply (increment_measurable i).mono ?_ le_rfl
    change coordinateSpace i ≤ ⨆ j ∈ Set.Iio n, coordinateSpace j
    exact le_iSup₂ (f := fun j (_ : j ∈ Set.Iio n) => coordinateSpace j) i
      (Finset.mem_range.mp hi)
  · intro i j hij s hs
    refine setIntegral_mono_on (walk_integrable i).integrableOn (walk_integrable j).integrableOn
      ((past.le i) s hs) ?_
    intro ω _
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      fun k _ _ => increment_nonneg k ω

private lemma independent_past (n : ℕ) : Indep (coordinateSpace n) (past n) P := by
  have hind : iIndep coordinateSpace P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) => b) (fun _ => measurable_id)
  have hd : Disjoint ({n} : Set ℕ) (Set.Iio n) := by simp
  simpa [past] using indep_iSup_of_disjoint coordinateSpace_le hind hd

private lemma map_coord (n : ℕ) : P.map (coord n) = coinLaw :=
  Measure.infinitePi_map_eval (fun _ : ℕ => coinLaw) n

private lemma increment_mean (n : ℕ) : ∫ ω, increment n ω ∂P = 1 / 2 := by
  calc
    _ = ∫ b, score b ∂P.map (coord n) :=
      (integral_map_of_stronglyMeasurable (show Measurable (coord n) from measurable_pi_apply n)
        (measurable_of_countable score).stronglyMeasurable).symm
    _ = _ := by
      rw [map_coord, coinLaw, integral_bernoulliMeasure]
      norm_num [score, half]

private lemma increment_variance (n : ℕ) :
    condVar (past n) (increment n) P =ᵐ[P] fun _ => (1 / 4 : ℝ) := by
  have hmean := condExp_indep_eq (coordinateSpace_le n) (past.le n)
    (increment_measurable n).stronglyMeasurable (independent_past n)
  rw [increment_mean] at hmean
  unfold condVar
  calc
    _ =ᵐ[P] P[(fun _ => (1 / 4 : ℝ)) | past n] := by
      apply condExp_congr_ae
      filter_upwards [hmean] with ω hω
      change (increment n ω - (P[increment n | past n]) ω)^2 = _
      rw [hω]
      unfold increment score
      split <;> norm_num
    _ =ᵐ[P] fun _ => (1 / 4 : ℝ) := by rw [condExp_const (past.le n)]

private lemma first_zero : P.real {ω | coord 0 ω = false} = (1 / 2 : ℝ) := by
  have hsingle : MeasurableSet ({false} : Set Bool) := measurableSet_singleton _
  change P.real (coord 0 ⁻¹' {false}) = _
  rw [← map_measureReal_apply (show Measurable (coord 0) from measurable_pi_apply 0) hsingle,
    map_coord, coinLaw,
    bernoulliMeasure_real_apply_of_notMem_of_mem half hsingle (by simp) (by simp)]
  norm_num [half, unitInterval.symm]

end OMA.P_mo_492357

open OMA.P_mo_492357 in
/-- The sum of independent fair Bernoulli increments has probability (1/2) of being zero
at time one, while each jump has conditional variance (1/4). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492357.main) := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h P past walk walk_submartingale
    (fun n => Filter.Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun i _ => increment_nonneg i ω)
    ⟨1, fun n => Filter.Eventually.of_forall fun ω => by
      change |(walk (n + 1) - walk n) ω| ≤ 1
      rw [walk_step, abs_of_nonneg (increment_nonneg n ω)]
      exact increment_le_one n ω⟩
    ⟨1 / 4, by norm_num, fun n => by
      rw [walk_step]
      exact (increment_variance n).ge⟩
  let a : ℝ := (1 / 4) / C
  have ha : 0 < a := div_pos (by norm_num) hC
  have hlower : (1 / 2 : ℝ) ≤ P.real {ω | walk 1 ω < a} := by
    rw [← first_zero]
    refine measureReal_mono ?_ (measure_ne_top P _)
    intro ω hω
    change coord 0 ω = false at hω
    change walk 1 ω < a
    simpa only [walk, Finset.sum_range_one, increment, score, hω, Bool.false_eq_true, if_false]
      using ha
  have hupper := hbound 1 (by decide) a ha
  have hrhs : C * a / Real.sqrt (↑(1 : ℕ) : ℝ) = 1 / 4 := by
    dsimp [a]
    field_simp
    norm_num
  rw [hrhs] at hupper
  linarith
