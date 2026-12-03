import OMAStatements.S_mo_322192

open OMA.S_mo_322192
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322192.main) := by
  classical
  intro h
  let w : ENNReal := ENNReal.ofReal (1 / 2)
  have hw_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hw_add : w + w = 1 := by
    change ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1
    rw [← ENNReal.ofReal_add hw_nonneg hw_nonneg,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]
  have hw_real : w.toReal = (1 / 2 : ℝ) :=
    ENNReal.toReal_ofReal hw_nonneg
  let μ : Measure ℝ :=
    w • Measure.dirac (0 : ℝ) + w • Measure.dirac (1 : ℝ)
  letI : IsProbabilityMeasure μ := by
    constructor
    simpa only [μ, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ (0 : ℝ)),
      Measure.dirac_apply_of_mem (Set.mem_univ (1 : ℝ)),
      smul_eq_mul, mul_one] using hw_add
  have hmass (s : Set ℝ) (hzero : (0 : ℝ) ∈ s) (hone : (1 : ℝ) ∉ s) :
      μ.real s = (1 / 2 : ℝ) := by
    have hdirac : Measure.dirac (1 : ℝ) s = 0 := by
      simp [Measure.dirac_apply, hone]
    simpa only [measureReal_def, μ, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem hzero, hdirac, smul_eq_mul,
      mul_one, mul_zero, add_zero] using hw_real
  have hB : μ.real ({0} : Set ℝ) = 1 / 2 :=
    hmass _ (by simp) (by simp)
  obtain ⟨δ, hδ, _, p, hp⟩ :=
    h ℝ μ ({0} : Set ℝ) (measurableSet_singleton (0 : ℝ))
      (by rw [hB] <;> norm_num) (by rw [hB] <;> norm_num)
  have hc : ContinuousAt (fun x : ℝ => x * p.eval x) (0 : ℝ) :=
    (continuous_id.mul p.continuous).continuousAt
  obtain ⟨r, hr, hnear⟩ :=
    Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  let ε : ℝ := min (min δ r) 1 / 2
  have hmin : 0 < min (min δ r) (1 : ℝ) :=
    lt_min (lt_min hδ hr) (by norm_num)
  have hε_pos : 0 < ε := div_pos hmin (by norm_num)
  have hε_min : ε < min (min δ r) 1 := by
    change min (min δ r) 1 / 2 < min (min δ r) 1
    linarith only [hmin]
  have hεδ : ε ≤ δ :=
    hε_min.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεr : ε < r :=
    hε_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_one : ε < 1 := hε_min.trans_le (min_le_right _ _)
  have hdist : dist ε 0 < r := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hε_pos] using hεr
  have hprod : ε * p.eval ε < 1 / 2 := by
    have hd : dist (ε * p.eval ε) 0 < 1 / 2 := by
      simpa only [zero_mul] using hnear hdist
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hblow : μ.real (blowup ({0} : Set ℝ) ε) = 1 / 2 := by
    apply hmass
    · change Metric.infDist (0 : ℝ) ({0} : Set ℝ) ≤ ε
      simpa only [Metric.infDist_singleton, dist_self] using hε_pos.le
    · change ¬ Metric.infDist (1 : ℝ) ({0} : Set ℝ) ≤ ε
      have hd : dist (1 : ℝ) 0 = 1 := by norm_num [Real.dist_eq]
      simpa only [Metric.infDist_singleton, hd] using (not_le.mpr hε_one)
  have hbound := hp ε hε_pos hεδ
  rw [hblow] at hbound
  linarith only [hbound, hprod]
