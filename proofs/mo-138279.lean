import OMAStatements.S_mo_138279

open OMA.S_mo_138279

/-- Contract each point along its segment to the basepoint, then follow the prescribed path. -/
private lemma wellPointed_starConvex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (b : s) (hs : StarConvex ℝ (b : E) s) : WellPointed b := by
  classical
  intro Z _ f p hf hp hstart
  let t : unitInterval × s → ℝ := fun q => q.1
  let d : unitInterval × s → ℝ := fun q => dist q.2 b
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  have hd : Continuous d := continuous_snd.dist continuous_const
  let c : unitInterval × s → ℝ := fun q => max 0 (d q - t q) / d q
  have hc₀ (q : unitInterval × s) : 0 ≤ c q :=
    div_nonneg (le_max_left ..) dist_nonneg
  have hc₁ (q : unitInterval × s) : c q ≤ 1 := by
    by_cases h : d q = 0
    · simp [c, h]
    · exact (div_le_one₀ (lt_of_le_of_ne dist_nonneg (Ne.symm h))).2
        (max_le dist_nonneg (sub_le_self _ q.1.2.1))
  -- The segment parametrization is adapted from `key_sep` in mo-374153.lean.
  let r : unitInterval × s → s := fun q =>
    ⟨AffineMap.lineMap (b : E) (q.2 : E) (c q), by
      apply hs.segment_subset q.2.2
      rw [segment_eq_image_lineMap]
      exact ⟨c q, ⟨hc₀ q, hc₁ q⟩, rfl⟩⟩
  have hr_end (q : unitInterval × s) (h : d q ≤ t q) : r q = b := by
    apply Subtype.ext
    change AffineMap.lineMap (b : E) (q.2 : E) (c q) = (b : E)
    simp [c, max_eq_left (sub_nonpos.mpr h)]
  have hr_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases h : d q = 0
    · have hqb : q.2 = b := dist_eq_zero.mp h
      have hrq : r q = b := hr_end q (h.symm ▸ q.1.2.1)
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun u hu => ?_⟩
      rw [hrq, Subtype.dist_eq]
      change dist (AffineMap.lineMap (b : E) (u.2 : E) (c u)) (b : E) < ε
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (hc₀ u),
        dist_comm (b : E) (u.2 : E)]
      calc
        c u * dist (u.2 : E) (b : E) ≤ d u :=
          mul_le_of_le_one_left dist_nonneg (hc₁ u)
        _ ≤ dist u q := by
          rw [Prod.dist_eq]
          exact hqb ▸ le_max_right _ _
        _ < ε := hu
    · have hc : ContinuousAt c q :=
        (continuous_const.max (hd.sub ht)).continuousAt.div hd.continuousAt h
      apply Topology.IsEmbedding.subtypeVal.continuousAt_iff.2
      change ContinuousAt
        (fun u : unitInterval × s => AffineMap.lineMap (b : E) (u.2 : E) (c u)) q
      simp only [AffineMap.lineMap_apply_module']
      exact (hc.smul (((continuous_subtype_val.comp continuous_snd).sub
        continuous_const).continuousAt)).add continuousAt_const
  let lag : unitInterval × s → unitInterval := fun q =>
    ⟨max 0 (t q - d q), le_max_left ..,
      max_le zero_le_one ((sub_le_self _ dist_nonneg).trans q.1.2.2)⟩
  have hlag : Continuous lag :=
    (continuous_const.max (ht.sub hd)).subtype_mk _
  refine ⟨fun q => if d q ≤ t q then p (lag q) else f (r q), ?_, ?_, ?_⟩
  · apply (hp.comp hlag).if_le (hf.comp hr_cont) hd ht
    intro q h
    have hlag0 : lag q = 0 := Subtype.ext (by change max 0 (t q - d q) = 0; simp [h])
    simpa only [Function.comp_apply, hlag0, hr_end q h.le] using hstart
  · intro x
    by_cases hx : x = b
    · subst x
      have hle : d (0, b) ≤ t (0, b) := by simp [d, t]
      have hlag0 : lag (0, b) = 0 := Subtype.ext (by simp [lag, t, d])
      simpa only [if_pos hle, hlag0] using hstart
    · have hd0 : d (0, x) ≠ 0 := fun h => hx (dist_eq_zero.mp h)
      have hnle : ¬ d (0, x) ≤ t (0, x) := by
        change ¬ dist x b ≤ 0
        exact not_le.mpr (dist_pos.mpr hx)
      have hc_eq : c (0, x) = 1 := by
        simpa [c, t, max_eq_right (show 0 ≤ d (0, x) from dist_nonneg)] using
          div_self hd0
      have hr0 : r (0, x) = x := Subtype.ext (by
        change AffineMap.lineMap (b : E) (x : E) (c (0, x)) = (x : E)
        rw [hc_eq, AffineMap.lineMap_apply_one])
      simp only [if_neg hnle, hr0]
  · intro u
    have hle : d (u, b) ≤ t (u, b) := by simpa [d, t] using u.2.1
    have hlag_u : lag (u, b) = u := Subtype.ext (by simp [lag, d, t, max_eq_right u.2.1])
    simp only [if_pos hle, hlag_u]

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  intro X E _ _ _ _ _ s e hs Z _ f p hf hp hstart
  obtain ⟨G, hG, hG₀, hGb⟩ := wellPointed_starConvex (e OnePoint.infty) hs Z
    (f ∘ e.symm) p (hf.comp e.continuous_symm) hp (by simpa using hstart)
  refine ⟨fun q => G (q.1, e q.2), hG.comp (continuous_fst.prodMk
    (e.continuous.comp continuous_snd)), ?_, ?_⟩
  · intro x
    simpa using hG₀ (e x)
  · exact hGb
