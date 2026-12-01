import OMAStatements.S_mo_76324

open MeasureTheory Set
open OMA.S_mo_76324 (reflection squaredDistance)

private theorem continuous_reflection (c : ℝ × ℝ) : Continuous (reflection c) := by
  unfold reflection
  exact (continuous_const.sub continuous_fst).prodMk
    (continuous_const.sub continuous_snd)

private theorem continuous_squaredDistance (p : ℝ × ℝ) :
    Continuous (fun x => squaredDistance x p) := by
  unfold squaredDistance
  exact ((continuous_fst.sub continuous_const).pow 2).add
    ((continuous_snd.sub continuous_const).pow 2)

/-- The measure of a preference region and that of its reflection sum to one
plus the measure of their overlap when the two regions cover the plane.
adapted from `volume_halfspace_inter_ball` in proofs/erdos-634.R1.H4.R1.H3.R1.H1.R1.H1.lean -/
private theorem measure_add_measure_of_reflection_cover
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {c : ℝ × ℝ}
    (h : MeasurePreserving (reflection c) μ μ) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hcover : s ∪ reflection c ⁻¹' s = univ) :
    1 + μ (s ∩ reflection c ⁻¹' s) = μ s + μ s := by
  have hpre : μ (reflection c ⁻¹' s) = μ s := by
    rw [← Measure.map_apply h.measurable hs, h.map_eq]
  have hsum := measure_union_add_inter (μ := μ) s (h.measurable hs)
  rwa [hcover, measure_univ, hpre] at hsum

private theorem pairwise_majorities
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {c : ℝ × ℝ} (h : MeasurePreserving (reflection c) μ μ) (p q : ℝ × ℝ) :
    (squaredDistance c p ≤ squaredDistance c q →
      (1 / 2 : ENNReal) ≤ μ {x | squaredDistance x p ≤ squaredDistance x q}) ∧
    (squaredDistance c p < squaredDistance c q →
      (1 / 2 : ENNReal) < μ {x | squaredDistance x p < squaredDistance x q}) := by
  let d (x : ℝ × ℝ) := squaredDistance x p - squaredDistance x q
  have hd : Continuous d := (continuous_squaredDistance p).sub (continuous_squaredDistance q)
  have hpair (x : ℝ × ℝ) : d x + d (reflection c x) = 2 * d c := by
    dsimp [d, squaredDistance, reflection]
    ring
  constructor
  · intro hc
    let s : Set (ℝ × ℝ) := {x | d x ≤ 0}
    have hcover : s ∪ reflection c ⁻¹' s = univ := by
      apply Set.eq_univ_of_forall
      intro x
      change d x ≤ 0 ∨ d (reflection c x) ≤ 0
      by_contra! hx
      have hc' : d c ≤ 0 := sub_nonpos.mpr hc
      linarith [hpair x]
    have hsum := measure_add_measure_of_reflection_cover h
      (isClosed_le hd continuous_const).measurableSet hcover
    have hle : (1 : ENNReal) ≤ μ s + μ s :=
      hsum ▸ le_add_right le_rfl
    have hhalf : (1 / 2 : ENNReal) ≤ μ s := by
      rw [ENNReal.div_le_iff' (by norm_num) (by simp), two_mul]
      exact hle
    simpa only [s, d, sub_nonpos] using hhalf
  · intro hc
    let s : Set (ℝ × ℝ) := {x | d x < 0}
    have hc' : d c < 0 := sub_neg.mpr hc
    have hcover : s ∪ reflection c ⁻¹' s = univ := by
      apply Set.eq_univ_of_forall
      intro x
      change d x < 0 ∨ d (reflection c x) < 0
      by_contra! hx
      linarith [hpair x]
    have hopen : IsOpen s := isOpen_lt hd continuous_const
    have hinter : 0 < μ (s ∩ reflection c ⁻¹' s) := by
      have hfixed : reflection c c = c := by
        unfold reflection
        exact Prod.ext (by dsimp; ring) (by dsimp; ring)
      apply (hopen.inter (hopen.preimage (continuous_reflection c))).measure_pos μ
      exact ⟨c, hc', show d (reflection c c) < 0 by rwa [hfixed]⟩
    have hsum := measure_add_measure_of_reflection_cover h hopen.measurableSet hcover
    have hlt : (1 : ENNReal) < μ s + μ s := by
      rw [← hsum]
      exact ENNReal.lt_add_right ENNReal.one_ne_top hinter.ne'
    have hhalf : (1 / 2 : ENNReal) < μ s := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp)), mul_two]
      exact hlt
    simpa only [s, d, sub_neg] using hhalf

theorem OMA.solution : type_of% @OMA.S_mo_76324.main := by
  intro μ _ _ c a hsymm
  have h : MeasurePreserving (reflection c) μ μ :=
    ⟨(continuous_reflection c).measurable, hsymm⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_min_image Finset.univ (fun i => squaredDistance c (a i)) Finset.univ_nonempty
  refine ⟨⟨i, fun j => (pairwise_majorities h (a i) (a j)).1 (hi j (Finset.mem_univ j))⟩, ?_⟩
  exact fun i hi j hj => (pairwise_majorities h (a i) (a j)).2 (hi j hj)
