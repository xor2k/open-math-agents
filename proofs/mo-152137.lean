import OMAStatements.S_mo_152137

open MeasureTheory OMA.S_mo_152137

private theorem pairing_eq_of_ae {Ω : Type} {d : ℕ} {X Y : Ω → (Fin d → ℝ) → ℝ}
    {ω : Ω} (h : X ω =ᵐ[volume] Y ω) (φ : (Fin d → ℝ) → ℝ) :
    pairing X ω φ = pairing Y ω φ :=
  integral_congr_ae (h.mono fun t ht => congrArg (· * φ t) ht)

private theorem genEq_of_modification {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X Y : Ω → (Fin d → ℝ) → ℝ}
    (hX : Measurable (Function.uncurry X)) (hY : Measurable (Function.uncurry Y))
    (hmod : IsModification P X Y) : GenEq P X Y := by
  have hmeas : MeasurableSet {z : Ω × (Fin d → ℝ) | X z.1 z.2 = Y z.1 z.2} :=
    measurableSet_eq_fun hX hY
  have hsections : ∀ᵐ ω ∂P, X ω =ᵐ[volume] Y ω := by
    apply (Measure.ae_ae_comm hmeas).2
    refine Filter.Eventually.of_forall fun t => ?_
    exact (mem_ae_iff_prob_eq_one
      (hmeas.preimage (measurable_id.prodMk measurable_const))).2 (hmod t)
  have htests : ∀ᵐ ω ∂P, ω ∈
      {ω | ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
        HasCompactSupport φ → pairing X ω φ = pairing Y ω φ} :=
    hsections.mono fun _ hω φ _ _ => pairing_eq_of_ae hω φ
  simpa [GenEq] using Measure.measure_inter_eq_of_ae (s := Set.univ) htests

private theorem exists_test_integral_lt {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) {x : Fin d → ℝ} (hx : f x < g x) :
    ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      HasCompactSupport φ ∧ (∫ t, f t * φ t) < ∫ t, g t * φ t := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hf hg).mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hnonneg : 0 ≤ (fun t => (g t - f t) * b t) := by
    intro t
    change 0 ≤ (g t - f t) * b t
    by_cases ht : t ∈ Metric.ball x r
    · exact mul_nonneg (sub_nonneg.mpr ((hball ht) : f t < g t).le) b.nonneg
    · rw [b.zero_of_le_dist (le_of_not_gt (Metric.mem_ball.not.mp ht)), mul_zero]
  have hbx : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hpos : 0 < ∫ t, (g t - f t) * b t :=
    ((hg.sub hf).mul b.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      b.hasCompactSupport.mul_left hnonneg
      (mul_ne_zero (sub_pos.mpr hx).ne' (by rw [hbx]; exact one_ne_zero))
  have hfi : Integrable (fun t => f t * b t) :=
    (hf.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  have hgi : Integrable (fun t => g t * b t) :=
    (hg.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  simp_rw [sub_mul] at hpos
  rw [integral_sub hgi hfi, sub_pos] at hpos
  exact ⟨b, b.contDiff, b.hasCompactSupport, hpos⟩

private theorem eq_of_test_integrals_eq {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → (∫ t, f t * φ t) = ∫ t, g t * φ t)
    (x : Fin d → ℝ) : f x = g x := by
  rcases lt_trichotomy (f x) (g x) with hlt | h | hgt
  · obtain ⟨φ, hsmooth, hcompact, hlt⟩ := exists_test_integral_lt hf hg hlt
    exact (hlt.ne (heq φ hsmooth hcompact)).elim
  · exact h
  · obtain ⟨φ, hsmooth, hcompact, hlt⟩ := exists_test_integral_lt hg hf hgt
    exact (hlt.ne (heq φ hsmooth hcompact).symm).elim

theorem OMA.solution : type_of% @OMA.S_mo_152137.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ P _ d X Y hX hY hmod
    exact genEq_of_modification hX.1 hY.1 hmod
  · classical
    intro hconverse
    let P : Measure PUnit := Measure.dirac PUnit.unit
    let X : PUnit → (Fin 1 → ℝ) → ℝ := fun _ _ => 0
    let Y : PUnit → (Fin 1 → ℝ) → ℝ := fun _ =>
      ({0} : Set (Fin 1 → ℝ)).indicator (fun _ => 1)
    have hnull : volume ({0} : Set (Fin 1 → ℝ)) = 0 := by
      simp [volume_pi]
    have hae (ω : PUnit) : X ω =ᵐ[volume] Y ω := by
      have h : ∀ᵐ t : Fin 1 → ℝ ∂volume, t ∉ ({0} : Set (Fin 1 → ℝ)) :=
        compl_mem_ae_iff.2 hnull
      exact h.mono fun _ ht => (Set.indicator_of_notMem ht _).symm
    have hX : Admissible X := ⟨measurable_const, fun _ => locallyIntegrable_zero⟩
    have hY : Admissible Y := by
      refine ⟨?_, fun ω => (hX.2 ω).congr (hae ω)⟩
      exact (measurable_const.indicator (measurableSet_singleton _)).comp measurable_snd
    have hgen : GenEq P X Y := by
      have hset : {ω | ∀ φ : (Fin 1 → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
          HasCompactSupport φ → pairing X ω φ = pairing Y ω φ} = Set.univ :=
        Set.eq_univ_of_forall fun ω φ _ _ => pairing_eq_of_ae (hae ω) φ
      simp [GenEq, hset, P]
    have hbad := hconverse PUnit P 1 X Y hX hY hgen 0
    simp [X, Y] at hbad
  · intro Ω _ P _ d X Y _ _ hX hY hgen t
    unfold GenEq at hgen
    apply one_le_prob_iff.mp
    rw [← hgen]
    exact measure_mono fun ω hω => eq_of_test_integrals_eq (hX ω) (hY ω) hω t
