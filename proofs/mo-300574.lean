import OMAStatements.S_mo_300574

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_300574
open scoped BigOperators Topology

private noncomputable def coordinateAverage (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, x i) / n

private theorem average_add (n : ℕ) (x y : ℕ → ℝ) :
    coordinateAverage n (x + y) = coordinateAverage n x + coordinateAverage n y := by
  simp only [coordinateAverage, Pi.add_apply, Finset.sum_add_distrib, add_div]

private theorem ae_average :
    ∀ᵐ x ∂cubeMeasure,
      Tendsto (fun n ↦ coordinateAverage n x) atTop (𝓝 (∫ x, x 0 ∂cubeMeasure)) := by
  have hEval (i : ℕ) : MeasurePreserving (fun x : ℕ → ℝ ↦ x i) cubeMeasure unif :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif) i
  have hInt : Integrable (fun x : ℝ ↦ x) unif :=
    continuous_id.integrableOn_Icc
  have hIndep : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i) cubeMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ unif) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  exact strong_law_ae_real (μ := cubeMeasure) (fun i x ↦ x i)
    ((hEval 0).integrable_comp_of_integrable hInt)
    (fun _ _ hij ↦ hIndep.indepFun hij)
    (fun i ↦ ⟨(hEval i).measurable.aemeasurable, (hEval 0).measurable.aemeasurable,
      (hEval i).map_eq.trans (hEval 0).map_eq.symm⟩)

private theorem ae_cube : ∀ᵐ x ∂cubeMeasure, x ∈ cube (1 / 2) := by
  change ∀ᵐ x ∂cubeMeasure, ∀ i : ℕ, |x i| ≤ (1 / 2 : ℝ)
  rw [ae_all_iff]
  intro i
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif) i).quasiMeasurePreserving
  have hInterval : ∀ᵐ t ∂unif, t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    unfold unif
    exact ae_restrict_mem measurableSet_Icc
  filter_upwards [h.ae hInterval] with x hx
  change x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) at hx
  exact abs_le.mpr (by simpa only [neg_div, Set.mem_Icc] using hx)

/-- The strong law gives a full-measure set with a fixed limiting coordinate average. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300574.main) := by
  intro h
  let m : ℝ := ∫ x, x 0 ∂cubeMeasure
  let A : Set (ℕ → ℝ) := cube (1 / 2) ∩ {x | Tendsto (fun n ↦ coordinateAverage n x) atTop (𝓝 m)}
  have hCube : MeasurableSet (cube (1 / 2)) := by
    rw [cube, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  have hA : MeasurableSet A := hCube.inter <|
    measurableSet_tendsto (𝓝 m) fun n ↦ by
      unfold coordinateAverage
      fun_prop
  let _ : IsProbabilityMeasure cubeMeasure := by unfold cubeMeasure; infer_instance
  have hFull : cubeMeasure A = 1 := (mem_ae_iff_prob_eq_one hA).mp <|
    ae_cube.and ae_average
  have hPos : 0 < cubeMeasure A := by rw [hFull]; exact zero_lt_one
  obtain ⟨s, _, ε, hε, hCopy⟩ :=
    h A A hA hA Set.inter_subset_left Set.inter_subset_left hPos hPos
  have hLimit (u : ℕ → ℝ) (hu : u ∈ cube 1) :
      Tendsto (fun n ↦ coordinateAverage n (s + ε • u)) atTop (𝓝 (m + m)) := by
    obtain ⟨a, ha, b, hb, hab⟩ := hCopy u hu
    rw [hab]
    simpa only [average_add] using ha.2.add hb.2
  have hCenter : Tendsto (fun n ↦ coordinateAverage n s) atTop (𝓝 (m + m)) := by
    simpa using hLimit 0 (by intro i; simp)
  have hShift := hLimit (fun _ ↦ 1) (by intro i; simp)
  have hConst : Tendsto (fun n ↦ coordinateAverage n (fun _ ↦ ε)) atTop (𝓝 ε) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [coordinateAverage, hn']
  have hShift' : Tendsto (fun n ↦ coordinateAverage n (s + ε • (fun _ ↦ 1 : ℕ → ℝ)))
      atTop (𝓝 (m + m + ε)) := by
    have heq : ε • (fun _ ↦ 1 : ℕ → ℝ) = fun _ ↦ ε := by ext i; simp
    rw [heq]
    simpa only [average_add] using hCenter.add hConst
  have heq := tendsto_nhds_unique hShift hShift'
  linarith
