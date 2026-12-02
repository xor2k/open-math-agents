import OMAStatements.S_mo_422675

open Set ProbabilityTheory OMA.S_mo_422675

private noncomputable abbrev pdfBound : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

private theorem hasDerivAt_density (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hpow : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have h : -(2 * x ^ (2 - 1) * 1) / 2 = -x := by norm_num; ring
    simpa only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, h] using
      ((hasDerivAt_id x).pow 2).neg.div_const 2
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm (-x), mul_comm (-x)]
  exact hpow.exp.const_mul pdfBound

private theorem norm_density_deriv_le (x : ℝ) :
    ‖-x * gaussianPDFReal 0 1 x‖ ≤ pdfBound := by
  have h : |x| ≤ Real.exp (x ^ 2 / 2) := by
    calc
      |x| ≤ x ^ 2 / 2 + 1 := by
        nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
      _ ≤ Real.exp (x ^ 2 / 2) := Real.add_one_le_exp _
  rw [norm_mul, norm_neg, Real.norm_eq_abs,
    Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  calc
    |x| * (pdfBound * Real.exp (-(x ^ 2) / 2))
        ≤ Real.exp (x ^ 2 / 2) * (pdfBound * Real.exp (-(x ^ 2) / 2)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = pdfBound := by
      rw [mul_left_comm, ← Real.exp_add, ← add_div, add_neg_cancel, zero_div,
        Real.exp_zero, mul_one]

private theorem norm_density_sub_le (x y : ℝ) :
    ‖gaussianPDFReal 0 1 y - gaussianPDFReal 0 1 x‖ ≤ pdfBound * ‖y - x‖ := by
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_density t).hasDerivWithinAt)
    (fun t _ => norm_density_deriv_le t) (mem_univ x) (mem_univ y)

private theorem hasDerivAt_normalCDF (x : ℝ) :
    HasDerivAt normalCDF (gaussianPDFReal 0 1 x) x := by
  have h : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_density t).continuousAt
  exact (h.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (1 / 2)

private theorem normalCDF_remainder (x d : ℝ) :
    ‖normalCDF (x + d) - normalCDF x - gaussianPDFReal 0 1 x * d‖ ≤
      pdfBound * ‖d‖ ^ 2 := by
  let g (t : ℝ) := normalCDF (x + t * d) - normalCDF x - t * (gaussianPDFReal 0 1 x * d)
  have hg (t : ℝ) :
      HasDerivAt g ((gaussianPDFReal 0 1 (x + t * d) - gaussianPDFReal 0 1 x) * d) t := by
    have ht : HasDerivAt (fun s : ℝ => x + s * d) d t := by
      simpa using ((hasDerivAt_id t).mul_const d).const_add x
    rw [sub_mul]
    simpa only [g, Function.comp_apply, id_eq, one_mul] using
      (((hasDerivAt_normalCDF (x + t * d)).comp t ht).sub_const (normalCDF x)).fun_sub
        ((hasDerivAt_id t).mul_const (gaussianPDFReal 0 1 x * d))
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(gaussianPDFReal 0 1 (x + t * d) - gaussianPDFReal 0 1 x) * d‖ ≤
        pdfBound * ‖d‖ ^ 2 := by
    have ht' : ‖t‖ ≤ 1 := by
      rw [Real.norm_of_nonneg ht.1]
      exact ht.2.le
    have htd : ‖(x + t * d) - x‖ ≤ ‖d‖ := by
      rw [add_sub_cancel_left, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg d) ht'
    rw [norm_mul]
    calc
      _ ≤ (pdfBound * ‖(x + t * d) - x‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (norm_density_sub_le x _) (norm_nonneg _)
      _ ≤ (pdfBound * ‖d‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htd (by positivity)) (norm_nonneg _)
      _ = pdfBound * ‖d‖ ^ 2 := by ring
  simpa [g] using
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hg t).hasDerivWithinAt) hbound

private theorem loss_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : Fin n → E →L[ℝ] ℝ) (q : Fin n → ℝ)
    {c w : E} {δ : ℝ} (hw : ‖w - c‖ ≤ δ) :
    ‖loss A q w - loss A q c - linearPart A q c w‖ ≤
      (pdfBound * (∑ i, ‖A i‖ ^ 2) / n) * δ ^ 2 := by
  let error (i : Fin n) :=
    normalCDF (A i w + q i) - normalCDF (A i c + q i) -
      gaussianPDFReal 0 1 (A i c + q i) * A i (w - c)
  have hi (i : Fin n) : ‖error i‖ ≤ (pdfBound * ‖A i‖ ^ 2) * δ ^ 2 := by
    have harg : A i c + q i + A i (w - c) = A i w + q i := by
      rw [map_sub]
      ring
    have hnorm : ‖A i (w - c)‖ ≤ ‖A i‖ * δ :=
      ((A i).le_opNorm (w - c)).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    calc
      ‖error i‖ ≤ pdfBound * ‖A i (w - c)‖ ^ 2 := by
        simpa only [harg, error] using normalCDF_remainder (A i c + q i) (A i (w - c))
      _ ≤ pdfBound * (‖A i‖ * δ) ^ 2 := by gcongr
      _ = (pdfBound * ‖A i‖ ^ 2) * δ ^ 2 := by ring
  calc
    ‖loss A q w - loss A q c - linearPart A q c w‖ =
        ‖(∑ i, error i) / (n : ℝ)‖ := by
      simp [loss, linearPart, error, Finset.sum_sub_distrib, sub_div]
    _ ≤ (∑ i, (pdfBound * ‖A i‖ ^ 2) * δ ^ 2) / (n : ℝ) := by
      rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      exact div_le_div_of_nonneg_right
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hi i)) (Nat.cast_nonneg n)
    _ = (pdfBound * (∑ i, ‖A i‖ ^ 2) / n) * δ ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_422675.main := by
  constructor
  · intro E _ _ n k _ hk A q cell c δ hc hcenter hr
    classical
    have hmin (j : Fin k) :
        ∃ z ∈ cell j, IsMinOn (linearPart A q (c j)) (cell j) z := by
      have hcont : Continuous (linearPart A q (c j)) := by
        unfold linearPart
        fun_prop
      exact (hc j).exists_isMinOn ⟨c j, hcenter j⟩ hcont.continuousOn
    choose z hz hzmin using hmin
    obtain ⟨best, _, hbest⟩ :=
      Finset.exists_min_image Finset.univ (fun j => loss A q (z j))
        ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    refine ⟨z, fun j => ⟨hz j, hzmin j⟩, best, fun j => hbest j (Finset.mem_univ j), ?_⟩
    intro w hw
    obtain ⟨j, hwj⟩ := mem_iUnion.mp hw
    have hzerr := abs_le.mp (loss_remainder A q (hr j (z j) (hz j)))
    have hwerr := abs_le.mp (loss_remainder A q (hr j w hwj))
    have hcompare : linearPart A q (c j) (z j) ≤ linearPart A q (c j) w := hzmin j hwj
    refine (hbest j (Finset.mem_univ j)).trans ?_
    linarith only [hcompare, hzerr.2, hwerr.1]
  · intro b
    have hmono : StrictMono normalCDF :=
      strictMono_of_hasDerivAt_pos hasDerivAt_normalCDF
        (fun x => gaussianPDFReal_pos 0 1 x one_ne_zero)
    exact ⟨b + 1, hmono (by linarith)⟩
