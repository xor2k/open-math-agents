import OMAStatements.S_mo_245214

open Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal

/-- On the two-point cycle, the first observation determines a parity of sampling times
at which the orbit is always at `false`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245214.main) := by
  intro hmain
  let P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (dirac false + dirac true)
  let A : Set Bool := {true}
  have : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top⟩
  have hnot : Measurable Bool.not := Measurable.of_discrete
  have hT : Ergodic Bool.not P := by
    refine ⟨⟨hnot, ?_⟩, ⟨?_⟩⟩
    · simp [P, Measure.map_smul, Measure.map_add _ _ hnot, map_dirac' hnot, add_comm]
    · intro s _ hs
      have hmem : true ∈ s ↔ false ∈ s := Set.ext_iff.mp hs false
      rw [Filter.eventuallyConst_set]
      by_cases h : false ∈ s
      · exact Or.inl (Filter.Eventually.of_forall fun b =>
          Bool.rec h (hmem.mpr h) b)
      · exact Or.inr (Filter.Eventually.of_forall fun b =>
          Bool.rec h (fun hb => h (hmem.mp hb)) b)
  let X (k : ℕ) : Bool → Bool := Bool.not^[k]
  let v (k : ℕ) (b : Bool) : ℕ := 2 * (k + 1) + if b then 1 else 0
  have hv (k : ℕ) (b : Bool) : 1 < v k b := by
    dsimp [v]
    omega
  have hv_step (k : ℕ) (b : Bool) : v k b < v (k + 1) b := by
    dsimp [v]
    omega
  have hv_past (k : ℕ) (b b' : Bool)
      (h : ∀ i, 1 ≤ i → i < v k b → X i b = X i b') : v k b' = v k b := by
    have hfirst : Bool.not b = Bool.not b' := h 1 le_rfl (hv k b)
    have hstate : b = b' := by simpa using hfirst
    rw [hstate]
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hP : 0 < P A := by
    simp [P, A]
  have hpos := hmain Bool P Bool.not Bool X v A hT
    (fun _ => Measurable.of_discrete)
    (fun k b => iterate_succ_apply Bool.not k b)
    (fun _ => Measurable.of_discrete)
    (fun k b => (hv k b).le) hv_step hv_past hA hP
  have htwo : Bool.not^[2] = id := by
    funext b
    cases b <;> rfl
  have heven (n : ℕ) : Bool.not^[2 * n] = id := by
    rw [iterate_mul, htwo, iterate_id]
  have hempty (k : ℕ) : {b | Bool.not^[v k b] b ∈ A} = ∅ := by
    ext b
    cases b
    · simp [v, heven, A]
    · simp [v, iterate_succ_apply', heven, A]
  simp only [hempty, measure_empty, Filter.limsup_const, lt_irrefl] at hpos
