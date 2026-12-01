import OMAStatements.S_mo_188358

/-!
A continuous function that is positive at a point is positive on a ball about that point.
A positive-measure fiber inside the ball therefore has strictly positive integral.
-/

open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_188358.main := by
  intro n _ F hF hfibers f g hf hg hfi hgi heq
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := Measure.hausdorffMeasure (n - 1 : ℝ)
  have nonpos (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : Continuous h)
      (hi : ∀ t z, 0 ≤ t → IntegrableOn h (F t ⁻¹' {z}) μ)
      (hz : ∀ t z, 0 ≤ t → (∫ y in F t ⁻¹' {z}, h y ∂μ) = 0)
      (x : EuclideanSpace ℝ (Fin n)) : h x ≤ 0 := by
    by_contra! hpos
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const hh) x hpos
    obtain ⟨t, z, ht, hsubset, hmass, _⟩ := hfibers x ε hε
    let s := F t ⁻¹' {z}
    have hs : MeasurableSet s := (isClosed_singleton.preimage (hF t ht)).measurableSet
    have hpositive (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ s) : 0 < h y :=
      hball (hsubset hy)
    have hae : 0 ≤ᵐ[μ.restrict s] h :=
      (ae_restrict_mem hs).mono fun y hy => (hpositive y hy).le
    have hsupport : Function.support h ∩ s = s :=
      Set.inter_eq_right.mpr fun y hy => (hpositive y hy).ne'
    have hIntegral : 0 < ∫ y in s, h y ∂μ :=
      (setIntegral_pos_iff_support_of_nonneg_ae hae (hi t z ht)).mpr
        (hsupport.symm ▸ hmass)
    exact hIntegral.ne' (hz t z ht)
  funext x
  apply le_antisymm
  · refine sub_nonpos.mp
      (nonpos (f - g) (hf.sub hg) (fun t z ht => (hfi t z ht).sub (hgi t z ht)) ?_ x)
    intro t z ht
    rw [integral_sub' (hfi t z ht) (hgi t z ht), heq t z ht, sub_self]
  · refine sub_nonpos.mp
      (nonpos (g - f) (hg.sub hf) (fun t z ht => (hgi t z ht).sub (hfi t z ht)) ?_ x)
    intro t z ht
    rw [integral_sub' (hgi t z ht) (hfi t z ht), heq t z ht, sub_self]
