import OMAStatements.S_mo_447614

open Metric

/-- Adding a pole with positive real part in the Cayley coordinate preserves the disk bound. -/
private lemma norm_interpolant_le_one {a b : ℂ} {t : ℝ} (ha : ‖a‖ ≤ 1) (hb : 0 ≤ b.re)
    (ht : 0 ≤ t) (hD : b + (t : ℂ) * (1 - a) ≠ 0) :
    ‖(b * a + (t : ℂ) * (1 - a)) / (b + (t : ℂ) * (1 - a))‖ ≤ 1 := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hD), one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm]
  have h : Complex.normSq (b + (t : ℂ) * (1 - a)) -
      Complex.normSq (b * a + (t : ℂ) * (1 - a)) =
      Complex.normSq b * (1 - Complex.normSq a) +
        2 * t * Complex.normSq (1 - a) * b.re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have ha' : 0 ≤ 1 - Complex.normSq a := by
    rw [← Complex.sq_norm]
    have := (sq_le_sq₀ (norm_nonneg a) zero_le_one).2 ha
    nlinarith
  have hnonneg : 0 ≤ Complex.normSq b * (1 - Complex.normSq a) +
      2 * t * Complex.normSq (1 - a) * b.re :=
    add_nonneg (mul_nonneg (Complex.normSq_nonneg _) ha')
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) (Complex.normSq_nonneg _)) hb)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_447614.main := by
  intro n f hf hnorm K hK hKU ε hε
  let E := EuclideanSpace ℂ (Fin (n + 2))
  let C := closedBall (0 : E) 1
  -- Enclose the test set in a smaller closed ball to use uniform continuity.
  obtain ⟨x, hx, hmax⟩ := (hK.insert (0 : E)).exists_isMaxOn
    (Set.insert_nonempty 0 K) (f := fun z : E => ‖z‖) continuous_norm.continuousOn
  let R : ℝ := ‖x‖
  have hR : R < 1 := by
    rcases Set.mem_insert_iff.mp hx with rfl | hxK
    · simp [R]
    · exact mem_ball_zero_iff.mp (hKU hxK)
  have hKR {z : E} (hz : z ∈ K) : ‖z‖ ≤ R := hmax (Set.mem_insert_of_mem _ hz)
  have hRC : closedBall (0 : E) R ⊆ ball 0 1 :=
    fun z hz => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous
      (hf.continuousOn.mono hRC)) (ε / 4) (by positivity)
  let d : ℝ := min (1 / 2) (min (η / 2) (ε / 8))
  have hd : 0 < d := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hd₁ : d ≤ 1 / 2 := min_le_left _ _
  have hdη : d ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let r : ℝ := 1 - d
  have hr₀ : 0 < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hrnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
  have hrd : ‖(r : ℂ) - 1‖ = d := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have heq : r - 1 = -d := by dsimp [r]; ring
    rw [heq, abs_neg, abs_of_pos hd]
  -- Dilation makes the argument interior and gives a strict norm bound.
  let F : E → ℂ := fun z => (r : ℂ) * f ((r : ℂ) • z)
  have hscale {z : E} (hz : z ∈ C) : (r : ℂ) • z ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, hrnorm]
    exact (mul_le_of_le_one_right hr₀.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr₁
  have hF {z : E} (hz : z ∈ C) : ‖F z‖ < 1 := by
    change ‖(r : ℂ) * f ((r : ℂ) • z)‖ < 1
    rw [norm_mul, hrnorm]
    exact (mul_le_of_le_one_right hr₀.le (hnorm _ (hscale hz))).trans_lt hr₁
  have hFa : AnalyticOnNhd ℂ F C := by
    intro z hz
    have hs : AnalyticAt ℂ (fun w : E => (r : ℂ) • w) z := by fun_prop
    have hcomp := (hf _ (hscale hz)).comp hs
    exact analyticAt_const.mul hcomp
  have hFclose {z : E} (hz : z ∈ K) : ‖F z - f z‖ < ε / 2 := by
    have hzC : z ∈ C := ball_subset_closedBall (hKU hz)
    have hszR : (r : ℂ) • z ∈ closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff, norm_smul, hrnorm]
      exact (mul_le_of_le_one_left (norm_nonneg z) hr₁.le).trans (hKR hz)
    have hzR : z ∈ closedBall (0 : E) R := mem_closedBall_zero_iff.mpr (hKR hz)
    have hdist : dist ((r : ℂ) • z) z < η := by
      rw [dist_eq_norm, show (r : ℂ) • z - z = ((r : ℂ) - 1) • z by simp [sub_smul],
        norm_smul, hrd]
      exact (mul_le_of_le_one_right hd.le (mem_closedBall_zero_iff.mp hzC)).trans_lt
        (by linarith)
    have hdiff := huc _ hszR _ hzR hdist
    rw [dist_eq_norm] at hdiff
    have heq : F z - f z =
        ((r : ℂ) - 1) * f ((r : ℂ) • z) + (f ((r : ℂ) • z) - f z) := by
      dsimp [F]
      ring
    calc
      ‖F z - f z‖ ≤ ‖((r : ℂ) - 1) * f ((r : ℂ) • z)‖ +
          ‖f ((r : ℂ) • z) - f z‖ := heq ▸ norm_add_le _ _
      _ < ε / 2 := by
        rw [norm_mul, hrd]
        have := mul_le_of_le_one_right hd.le (hnorm _ (hscale hzC))
        linarith
  let w : E →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin (n + 2) => ℂ) 0
  let B : E → ℂ := fun z => 1 - w z
  let t : ℝ := ε * (1 - R) / 8
  have ht : 0 < t := by dsimp [t]; positivity
  let T : E → ℂ := fun z => (t : ℂ) * (1 - F z)
  let D : E → ℂ := fun z => B z + T z
  -- Clear the denominator of the pole at the first coordinate vector.
  let g : E → ℂ := fun z => (B z * F z + T z) / D z
  have hw (z : E) : ‖w z‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
  have hB (z : E) : 1 - ‖z‖ ≤ (B z).re := by
    change 1 - ‖z‖ ≤ (1 - w z).re
    rw [Complex.sub_re, Complex.one_re]
    exact sub_le_sub_left ((Complex.re_le_norm _).trans (hw z)) _
  have hT {z : E} (hz : z ∈ C) : 0 < (T z).re := by
    change 0 < ((t : ℂ) * (1 - F z)).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_re, Complex.one_re]
    exact mul_pos ht (sub_pos.mpr ((Complex.re_le_norm _).trans_lt (hF hz)))
  have hB₀ {z : E} (hz : z ∈ C) : 0 ≤ (B z).re :=
    (sub_nonneg.mpr (mem_closedBall_zero_iff.mp hz)).trans (hB z)
  have hD {z : E} (hz : z ∈ C) : D z ≠ 0 := by
    have hpos : 0 < (D z).re := by
      change 0 < (B z + T z).re
      rw [Complex.add_re]
      exact add_pos_of_nonneg_of_pos (hB₀ hz) (hT hz)
    intro heq
    simp [heq] at hpos
  have hg : AnalyticOnNhd ℂ g C := by
    intro z hz
    have hBa : AnalyticAt ℂ B z := analyticAt_const.sub (w.analyticAt z)
    have hTa : AnalyticAt ℂ T z := analyticAt_const.mul (analyticAt_const.sub (hFa z hz))
    exact (((hBa.mul (hFa z hz)).add hTa).div (hBa.add hTa) (hD hz))
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hg.fderiv.continuousOn
  have hLip : LipschitzOnWith L.toNNReal g C :=
    (convex_closedBall (0 : E) 1).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hg z hz).differentiableAt) (fun z hz => by
        change ‖fderiv ℂ g z‖ ≤ (L.toNNReal : ℝ)
        exact (hL z hz).trans (Real.le_coe_toNNReal L))
  refine ⟨g, L.toNNReal, hg.mono ball_subset_closedBall, hLip, ?_, ?_, ?_⟩
  · intro z hz
    exact norm_interpolant_le_one (hF hz).le (hB₀ hz) ht.le (hD hz)
  · let p : E := PiLp.single 2 0 1
    have hp : p ∈ C := by
      rw [mem_closedBall_zero_iff]
      change ‖(PiLp.single 2 0 1 : E)‖ ≤ 1
      rw [PiLp.norm_single, norm_one]
    have hBp : B p = 0 := by
      change 1 - (PiLp.single 2 0 1 : E).ofLp 0 = 0
      simp
    have hTp : T p ≠ 0 := by
      have hh := hD hp
      simpa [D, hBp] using hh
    change (B p * F p + T p) / (B p + T p) = 1
    simp [hBp, hTp]
  · intro z hz
    have hzC : z ∈ C := ball_subset_closedBall (hKU hz)
    have hDlb : 1 - R ≤ ‖D z‖ := calc
      1 - R ≤ 1 - ‖z‖ := sub_le_sub_left (hKR hz) _
      _ ≤ (B z).re := hB z
      _ ≤ (D z).re := by
        change (B z).re ≤ (B z + T z).re
        rw [Complex.add_re]
        linarith [hT hzC]
      _ ≤ ‖D z‖ := Complex.re_le_norm _
    have h1F : ‖1 - F z‖ ≤ 2 := calc
      ‖1 - F z‖ ≤ ‖(1 : ℂ)‖ + ‖F z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hF hzC]
    have hdiff : g z - F z = ((t : ℂ) * (1 - F z)^2) / D z := by
      change (B z * F z + T z) / D z - F z = _
      rw [div_sub' (hD hzC)]
      congr 1
      dsimp [D, T]
      ring
    have hclose : ‖g z - F z‖ ≤ ε / 2 := by
      rw [hdiff, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hD hzC)), norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      calc
        t * ‖1 - F z‖ ^ 2 ≤ t * 2 ^ 2 :=
          mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 h1F) ht.le
        _ = ε / 2 * (1 - R) := by dsimp [t]; ring
        _ ≤ ε / 2 * ‖D z‖ := mul_le_mul_of_nonneg_left hDlb (by positivity)
    calc
      ‖g z - f z‖ = ‖(g z - F z) + (F z - f z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖g z - F z‖ + ‖F z - f z‖ := norm_add_le _ _
      _ < ε := by linarith [hFclose hz]
