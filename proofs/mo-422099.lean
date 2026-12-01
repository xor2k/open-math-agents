import OMAStatements.S_mo_422099

open MeasureTheory
open scoped InnerProductSpace

/-- As in the proof of `mo-422025`, the covariance plateau forces equality in `L²`
at nearby times. Two steps of length `ε` then contradict the strictly smaller
second moment at lag `2 * ε`. -/
theorem OMA.solution : type_of% @OMA.S_mo_422099.main := by
  intro ε δ hε hεδ Ω _ P _
  rintro ⟨X, hLp, hcov⟩
  let Y (s : Set.Ici (0 : ℝ)) : Lp ℝ 2 P := (hLp s).toLp (X s)
  have hY (s t : Set.Ici (0 : ℝ)) : ⟪Y s, Y t⟫_ℝ =
      Real.log (δ / max ε (min |(t : ℝ) - (s : ℝ)| δ)) := by
    rw [← hcov s t, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hLp s).coeFn_toLp, (hLp t).coeFn_toLp] with ω hs ht
    rw [Real.inner_apply]
    exact congrArg₂ (· * ·) hs ht
  have hplateau (s t : Set.Ici (0 : ℝ)) (h : |(t : ℝ) - (s : ℝ)| ≤ ε) :
      ⟪Y s, Y t⟫_ℝ = Real.log (δ / ε) := by
    rw [hY, max_eq_left ((min_le_left _ _).trans h)]
  have hdiag (s : Set.Ici (0 : ℝ)) : ⟪Y s, Y s⟫_ℝ = Real.log (δ / ε) :=
    hplateau s s (by simpa using hε.le)
  have heq (s t : Set.Ici (0 : ℝ)) (h : |(t : ℝ) - (s : ℝ)| ≤ ε) : Y s = Y t := by
    have hc := hplateau s t h
    have hc' := hplateau t s (by rwa [abs_sub_comm])
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, hdiag, hc, hc', sub_self]
  let a : Set.Ici (0 : ℝ) := ⟨0, by simp⟩
  let b : Set.Ici (0 : ℝ) := ⟨ε, hε.le⟩
  let c : Set.Ici (0 : ℝ) := ⟨2 * ε, Set.mem_Ici.mpr (by positivity)⟩
  have hab : Y a = Y b := heq a b (by
    change |ε - 0| ≤ ε
    rw [sub_zero, abs_of_pos hε])
  have hbc : Y b = Y c := heq b c (by
    change |2 * ε - ε| ≤ ε
    rw [show 2 * ε - ε = ε by ring, abs_of_pos hε])
  have hac : ⟪Y a, Y c⟫_ℝ = Real.log (δ / ε) := by
    rw [← hab.trans hbc, hdiag]
  have hδ : 0 < δ := hε.trans hεδ
  have hmin : ε < min (2 * ε) δ := lt_min (by linarith) hεδ
  have hlt : Real.log (δ / min (2 * ε) δ) < Real.log (δ / ε) :=
    Real.log_lt_log (div_pos hδ (hε.trans hmin)) (div_lt_div_of_pos_left hδ hε hmin)
  rw [hY] at hac
  change Real.log (δ / max ε (min |2 * ε - 0| δ)) = Real.log (δ / ε) at hac
  rw [sub_zero, abs_of_nonneg (by positivity), max_eq_right hmin.le] at hac
  exact hlt.ne hac
