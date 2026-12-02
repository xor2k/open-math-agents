import OMAStatements.S_mo_356319

open Filter Set OMA.S_mo_356319
open scoped Topology

private theorem quadraticEnvelope (κ l u x : ℝ) (hκ : 0 ≤ κ) (hl : l ≤ x) (hu : x ≤ u) :
    midTangent κ l u x ≤ headLoss κ x ∧
    headLoss κ x ≤ chord κ l u x ∧
    chord κ l u x - midTangent κ l u x = κ * (u - l) ^ 2 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · apply sub_nonneg.mp
    calc
      0 ≤ κ * (x - (l + u) / 2) ^ 2 := mul_nonneg hκ (sq_nonneg _)
      _ = headLoss κ x - midTangent κ l u x := by
        unfold headLoss midTangent
        ring
  · apply sub_nonneg.mp
    calc
      0 ≤ κ * ((x - l) * (u - x)) :=
        mul_nonneg hκ (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
      _ = chord κ l u x - headLoss κ x := by
        unfold chord headLoss
        ring
  · unfold chord midTangent
    ring

theorem OMA.solution : type_of% @OMA.S_mo_356319.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact quadraticEnvelope
  · intro κ l u x y hκ hl hu hyLower hyUpper
    obtain ⟨hLower, hUpper, hWidth⟩ := quadraticEnvelope κ l u x hκ hl hu
    rw [← hWidth, abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro X C R hCR f fR hObjective L hL xh hxh
    have lowerBound (x : X) (hx : x ∈ C) : L ≤ f x :=
      (hL x (hCR hx)).trans (hObjective x hx)
    exact ⟨lowerBound xh hxh, fun x hx =>
      ⟨lowerBound x hx, sub_le_sub_left (lowerBound x hx) _⟩⟩
  · intro X C f app δ hError y hy hMin x hx
    have hyError := (abs_le.mp (hError y hy)).1
    have hxError := (abs_le.mp (hError x hx)).2
    linarith [hMin x hx]
  · intro ε hε
    let d : ℝ := min (ε / 2) 1
    have hd : 0 < d := lt_min (half_pos hε) zero_lt_one
    have hd1 : d ≤ 1 := min_le_right _ _
    have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hSquare : d ^ 2 ≤ d := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hd1 hd.le
    refine ⟨d, hd, hSquare.trans_lt hdε, ⟨d, rfl, by simp [headLoss]⟩, ?_⟩
    rintro ⟨x, hxd, hx⟩
    have hChord : chord 1 0 (2 * d) d = 2 * d ^ 2 := by
      unfold chord
      ring
    rw [hxd, hChord] at hx
    linarith [pow_pos hd 2]
  · intro X _ D hCompact paths hPaths res f hRes hF ε hε hResidual v hv
    obtain ⟨z, hz, φ, hφ, hPathLimit⟩ := hCompact.isSeqCompact hPaths
    have hεLimit : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) :=
      hε.comp hφ.tendsto_atTop
    have hAbsLimit : Tendsto (fun n => |res (paths (φ n))|) atTop (𝓝 (|res z|)) :=
      ((hRes.tendsto z).comp hPathLimit).abs
    have hAbs : |res z| ≤ 0 :=
      le_of_tendsto_of_tendsto' hAbsLimit hεLimit (fun n => hResidual (φ n))
    have hFLimit : Tendsto (fun n => f (paths (φ n))) atTop (𝓝 (f z)) :=
      (hF.tendsto z).comp hPathLimit
    exact ⟨z, hz, abs_eq_zero.mp (le_antisymm hAbs (abs_nonneg _)),
      le_of_tendsto' hFLimit (fun n => hv (φ n))⟩
