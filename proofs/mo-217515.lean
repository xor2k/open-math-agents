import OMAStatements.S_mo_217515

open MeasureTheory Filter Topology NNReal OMA.S_mo_217515

private theorem constantSemimartingale {Ω : Type} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) : IsSemimartingale ℱ P (fun _ _ => 1) := by
  have hcadlag : IsCadlag (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) := by
    intro ω t
    exact ⟨continuousWithinAt_const, fun _ => ⟨0, tendsto_const_nhds⟩⟩
  have hlocal : IsLocalMartingale ℱ P (fun _ _ => 0) := by
    refine ⟨hcadlag, fun _ _ => ⊤, ?_, ?_, ?_, ?_⟩
    · intro n t
      simp
    · exact fun _ => monotone_const
    · exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => le_top
    · intro n
      rw [stoppedProcess_const_top]
      exact martingale_zero ℝ ℱ P
  refine ⟨stronglyMeasurable_const, fun _ _ => 0, fun _ _ => 0, hlocal, fun _ => rfl,
    fun _ => measurable_const, hcadlag, fun _ => rfl, ?_, ?_⟩
  · intro ω t
    unfold BoundedVariationOn
    rw [(eVariationOn.eq_zero_iff _).2 (by simp)]
    simp
  · intros
    simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217515.main) := by
  classical
  intro claim
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have : IsProbabilityMeasure P := by
    rw [isProbabilityMeasure_iff]
    change (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp [Real.volume_Icc]
  let ℱ : Filtration ℝ≥0 (borel ℝ) := ⊥
  let X : ℝ≥0 → ℝ → ℝ := fun _ _ => 1
  let Q : ℝ≥0 → ℝ → ℝ := fun t ω => if ω ∈ Set.range (fun n : ℕ => (t : ℝ) - n) then 1 else 0
  -- At each fixed time, the candidate quadratic variation vanishes outside a countable set.
  have hQ : IsQuadVar P X Q := by
    intro t δ hδ η hη
    refine ⟨1, zero_lt_one, ?_⟩
    intro N p _ _ _ _
    -- adapted from `fails` in mo-315664.lean
    have hnull : P (Set.range (fun n : ℕ => (t : ℝ) - n)) = 0 :=
      (Set.countable_range _).measure_zero P
    have hsmall : P {ω | δ < |qvSum X p N ω - Q t ω|} = 0 := by
      apply measure_mono_null _ hnull
      intro ω hω
      by_contra hω'
      have hzero : Q t ω = 0 := if_neg hω'
      change δ < |qvSum X p N ω - Q t ω| at hω
      have : δ < (0 : ℝ) := by simpa [qvSum, X, hzero] using hω
      exact (not_lt_of_ge hδ.le) this
    rw [hsmall]
    exact ENNReal.ofReal_pos.mpr hη
  have hlim := claim ℝ P ℱ X Q (constantSemimartingale ℱ P) hQ
  -- Along each path, the ratio is one at every nonnegative time of the form ω + n.
  obtain ⟨ω, hω⟩ := hlim.exists
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_order.1 hω).2 1 zero_lt_one)
  obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ) - ω)
  have hTn : (T : ℝ) ≤ ω + n := by linarith
  let t : ℝ≥0 := ⟨ω + n, T.coe_nonneg.trans hTn⟩
  have ht : T ≤ t := hTn
  have hw : ω ∈ Set.range (fun n : ℕ => (t : ℝ) - n) := ⟨n, by
    change ω + (n : ℝ) - n = ω
    exact add_sub_cancel_right _ _⟩
  have hone : Q t ω = 1 := if_pos hw
  have hratio : X t ω / Q t ω < 1 := hT t ht
  simp [X, hone] at hratio
