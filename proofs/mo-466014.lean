import OMAStatements.S_mo_466014

open OMA.S_mo_466014
open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466014.main) := by
  intro h
  let y : Fin 0 → ℝ := 0
  obtain ⟨U, g, hU, hy, hg, hagree⟩ :=
    h 0 univ y 1 1 isOpen_univ (mem_univ y) (by norm_num) (by norm_num)
  let axis : ℝ → (Fin 0 → ℝ) × (ℝ × ℝ) := fun t => (y, (t, 0))
  let f : ℝ → ℝ := g ∘ axis
  have ha : DifferentiableAt ℝ axis 0 := by
    dsimp [axis]
    fun_prop
  have hd : DifferentiableAt ℝ g (axis 0) :=
    (hg.differentiableOn (by simp) _ hy).differentiableAt (hU.mem_nhds hy)
  have hf : DifferentiableAt ℝ f 0 := hd.comp 0 ha
  have hp : HasDerivAt (fun t : ℝ => 2 * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 : ℝ)
  have hz : HasDerivAt (fun t : ℝ => f (2 * t ^ 2)) 0 0 := by
    have hbase : HasDerivAt f (deriv f 0) (2 * (0 : ℝ) ^ 2) := by
      simpa using hf.hasDerivAt
    simpa [Function.comp_def] using hbase.comp 0 hp
  have hopen : IsOpen ((fun t : ℝ => axis (2 * t ^ 2)) ⁻¹' U) := by
    apply hU.preimage
    dsimp [axis]
    fun_prop
  have hmem : (0 : ℝ) ∈ (fun t : ℝ => axis (2 * t ^ 2)) ⁻¹' U := by
    simpa [axis] using hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have heq : EqOn (fun t : ℝ => f (2 * t ^ 2)) (fun t : ℝ => t / Real.sqrt 2)
      (Icc 0 δ) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := by
      have hh : t ≤ (1 : ℝ) / 2 := ht.2.trans (min_le_right _ _)
      linarith
    have htr : t < r := by
      have hh : t ≤ r / 2 := ht.2.trans (min_le_left _ _)
      linarith
    have hin : axis (2 * t ^ 2) ∈ U :=
      hball (by simpa [Real.dist_eq, abs_of_nonneg ht0] using htr)
    have hround : roundNormal (t, t) = (2 * t ^ 2, 0) := by
      simp [roundNormal, pow_two]
    have hag := hagree y (mem_univ y) t ⟨ht0, ht1⟩ t ⟨ht0, ht1⟩
      (by simpa [hround, axis] using hin)
    have heval : f (2 * t ^ 2) = inverseRadius (t, t) := by
      simpa [hround, f, axis, Function.comp_def] using hag
    change f (2 * t ^ 2) = t / Real.sqrt 2
    rw [heval]
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp [inverseRadius]
    have htne : t ≠ 0 := ne_of_gt htpos
    have hs : Real.sqrt (t ^ 2 + t ^ 2) = Real.sqrt 2 * t := by
      rw [show t ^ 2 + t ^ 2 = 2 * t ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq ht0]
    simp only [inverseRadius, htne, or_self, if_false, hs]
    have hsne : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    field_simp
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hz' : HasDerivWithinAt (fun t : ℝ => t / Real.sqrt 2) 0 (Icc 0 δ) 0 :=
    hz.hasDerivWithinAt.congr heq.symm (heq h0).symm
  have hlin : HasDerivWithinAt (fun t : ℝ => t / Real.sqrt 2) (1 / Real.sqrt 2)
      (Icc 0 δ) 0 := ((hasDerivAt_id (0 : ℝ)).div_const _).hasDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (Icc 0 δ) 0 := uniqueDiffOn_Icc hδ _ h0
  have he : (0 : ℝ) = 1 / Real.sqrt 2 :=
    (hz'.derivWithin hu).symm.trans (hlin.derivWithin hu)
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  exact (ne_of_gt hpos) he.symm
