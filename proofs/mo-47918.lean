import OMAStatements.S_mo_47918

open OMA.S_mo_47918
open scoped BigOperators RealInnerProductSpace

lemma oma47918_min {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]
    [ProperSpace E] (p : ι → E) (r : ℝ) (i₀ : ι) (c₀ : E) :
    ∃ c : E, dist c (p i₀) ≤ r + Real.sqrt (radialCost p r c₀) ∧
      ∀ x : E, radialCost p r c ≤ radialCost p r x := by
  classical
  have bound (x : E) : (dist (p i₀) x - r)^2 ≤ radialCost p r x := by
    exact Finset.single_le_sum (f := fun i => (dist (p i) x - r)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
  have nonneg : 0 ≤ radialCost p r c₀ := (sq_nonneg _).trans (bound c₀)
  have inside (x : E) (hx : radialCost p r x ≤ radialCost p r c₀) :
      x ∈ Metric.closedBall (p i₀) (r + Real.sqrt (radialCost p r c₀)) := by
    rw [Metric.mem_closedBall, dist_comm x]
    have h := (bound x).trans hx
    have hs := Real.sq_sqrt nonneg
    have hn := Real.sqrt_nonneg (radialCost p r c₀)
    nlinarith
  have hc : Continuous (radialCost p r) := by
    unfold radialCost
    fun_prop
  obtain ⟨c, hcb, hmin⟩ :=
    (isCompact_closedBall (p i₀) (r + Real.sqrt (radialCost p r c₀))).exists_isMinOn
      ⟨c₀, inside c₀ le_rfl⟩ hc.continuousOn
  refine ⟨c, Metric.mem_closedBall.mp hcb, fun x => ?_⟩
  by_cases hx : radialCost p r x ≤ radialCost p r c₀
  · exact hmin (inside x hx)
  · exact (hmin (inside c₀ le_rfl)).trans (le_of_not_ge hx)

lemma oma47918_lip {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]
    (p : ι → E) (r : ℝ) (x y : E) :
    |radialCost p r x - radialCost p r y| ≤
      dist x y * (∑ i, (|dist (p i) x - r| + |dist (p i) y - r|)) := by
  unfold radialCost
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h₁ := dist_triangle (p i) x y
  have h₂ := dist_triangle (p i) y x
  rw [dist_comm y x] at h₂
  have h : |(dist (p i) x - r) - (dist (p i) y - r)| ≤ dist x y := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |(dist (p i) x - r)^2 - (dist (p i) y - r)^2| =
        |(dist (p i) x - r) - (dist (p i) y - r)| *
          |(dist (p i) x - r) + (dist (p i) y - r)| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ _ := mul_le_mul h (abs_add_le ..) (abs_nonneg _) dist_nonneg

lemma oma47918_direction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z u₀ : E) (r : ℝ) (hr : 0 ≤ r) (hu₀ : ‖u₀‖ = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ ‖z - r • u‖ = |‖z‖ - r| := by
  by_cases hz : z = 0
  · refine ⟨u₀, hu₀, ?_⟩
    simp [hz, norm_smul, hu₀, abs_of_nonneg hr]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn]
    · have he : z - (r * ‖z‖⁻¹) • z = (1 - r * ‖z‖⁻¹) • z := by
        rw [sub_smul, one_smul]
      rw [smul_smul, he, norm_smul, Real.norm_eq_abs]
      calc
        |1 - r * ‖z‖⁻¹| * ‖z‖ = |(1 - r * ‖z‖⁻¹) * ‖z‖| := by
          rw [abs_mul, abs_of_nonneg (norm_nonneg z)]
        _ = |‖z‖ - r| := by
          congr 1
          field_simp [hn]

lemma oma47918_dirs {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : ι → E) (r : ℝ) (c u₀ : E) (hr : 0 ≤ r)
    (hu₀ : ‖u₀‖ = 1) :
    ∃ u : ι → E, (∀ i, ‖u i‖ = 1) ∧
      directionCost p u r c = radialCost p r c ∧
      ∀ v : ι → E, (∀ i, ‖v i‖ = 1) → radialCost p r c ≤ directionCost p v r c := by
  classical
  choose u hu he using fun i => oma47918_direction (p i - c) u₀ r hr hu₀
  refine ⟨u, hu, ?_, ?_⟩
  · unfold directionCost radialCost
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_add_eq_sub_sub, he i, dist_eq_norm, sq_abs]
  · intro v hv
    unfold directionCost radialCost
    apply Finset.sum_le_sum
    intro i _
    rw [sub_add_eq_sub_sub, dist_eq_norm]
    have hn : ‖r • v i‖ = r := by
      simp [norm_smul, hv i, Real.norm_eq_abs, abs_of_nonneg hr]
    have h := abs_norm_sub_norm_le (p i - c) (r • v i)
    rw [hn] at h
    calc
      (‖p i - c‖ - r)^2 = |‖p i - c‖ - r|^2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h 2

lemma oma47918_center {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p u : ι → E) (r : ℝ) (c : E) :
    directionCost p u r c = directionCost p u r (centerFor p u r) +
      (Fintype.card ι : ℝ) * ‖c - centerFor p u r‖^2 := by
  classical
  let m := centerFor p u r
  let q := fun i => p i - r • u i
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hm : (Fintype.card ι : ℝ) • m = ∑ i, q i := by
    change (Fintype.card ι : ℝ) • ((Fintype.card ι : ℝ)⁻¹ • (∑ i, q i)) = _
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hz : (∑ i, (q i - m)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, hm, sub_self]
  have hi : (∑ i, ⟪q i - m, c - m⟫) = 0 := by
    rw [← sum_inner, hz]
    simp
  have hterm (i : ι) : ‖p i - (c + r • u i)‖^2 =
      ‖q i - m‖^2 + ‖c - m‖^2 - 2 * ⟪q i - m, c - m⟫ := by
    have he : p i - (c + r • u i) = (q i - m) - (c - m) := by
      dsimp [q]
      abel
    rw [he, norm_sub_pow_two_real]
    ring
  have hbase (i : ι) : p i - (m + r • u i) = q i - m := by
    dsimp [q]
    abel
  change directionCost p u r c = directionCost p u r m +
    (Fintype.card ι : ℝ) * ‖c - m‖^2
  unfold directionCost
  simp only [hterm, hbase, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hi, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_47918.main := by
  intro ι E _ _ _ _ _ p r i₀ c₀ u₀ hr hu₀
  exact ⟨oma47918_min p r i₀ c₀, oma47918_lip p r,
    fun c => oma47918_dirs p r c u₀ hr hu₀, fun u c => oma47918_center p u r c⟩
