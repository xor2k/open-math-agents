import OMAStatements.S_mo_355861

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace OMA.S_mo_355861

private def latticePoint (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩

private def unitInterval (m : ℤ) : Set ℝ :=
  Ico ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)

private def unitSquare (p : ℤ × ℤ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (unitInterval p.1 ×ˢ unitInterval p.2)

private def nearestLatticePoint (z : ℂ) : ℤ × ℤ :=
  (⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋)

private theorem mem_unitInterval_iff (x : ℝ) (m : ℤ) :
    x ∈ unitInterval m ↔ ⌊x + 1 / 2⌋ = m := by
  rw [Int.floor_eq_iff]
  change ((m : ℝ) - 1 / 2 ≤ x ∧ x < (m : ℝ) + 1 / 2) ↔
    ((m : ℝ) ≤ x + 1 / 2 ∧ x + 1 / 2 < (m : ℝ) + 1)
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩

private theorem mem_unitSquare_iff (z : ℂ) (p : ℤ × ℤ) :
    z ∈ unitSquare p ↔ nearestLatticePoint z = p := by
  simp [unitSquare, nearestLatticePoint, mem_unitInterval_iff, Prod.ext_iff]

private theorem dist_le_one_of_mem_unitSquare {z : ℂ} {p : ℤ × ℤ}
    (h : z ∈ unitSquare p) : dist z (latticePoint p) ≤ 1 := by
  change z.re ∈ unitInterval p.1 ∧ z.im ∈ unitInterval p.2 at h
  rcases h with ⟨⟨hre₁, hre₂⟩, ⟨him₁, him₂⟩⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hre : |z.re - (p.1 : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have him : |z.im - (p.2 : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [Complex.sub_re, Complex.sub_im, latticePoint]
  linarith

private theorem measurableSet_unitSquare (p : ℤ × ℤ) : MeasurableSet (unitSquare p) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

private theorem volume_unitSquare (p : ℤ × ℤ) : volume (unitSquare p) = 1 := by
  rw [unitSquare, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change ((volume : Measure ℝ).prod volume) _ = _
  rw [Measure.prod_prod]
  norm_num [unitInterval, Real.volume_Ico]

private theorem volume_union_unitSquare (s : Finset (ℤ × ℤ)) :
    volume (⋃ p ∈ s, unitSquare p) = (s.card : ℝ≥0∞) := by
  rw [measure_biUnion_finset (μ := volume) ?_ (fun p _ => measurableSet_unitSquare p)]
  · simp [volume_unitSquare]
  · intro p _ q _ hpq
    refine Set.disjoint_left.mpr fun z hp hq => hpq ?_
    exact ((mem_unitSquare_iff z p).mp hp).symm.trans ((mem_unitSquare_iff z q).mp hq)

private theorem int_mem_Icc_of_abs_le {R : ℝ} {m : ℤ} (h : |(m : ℝ)| ≤ R) :
    m ∈ Finset.Icc (-⌈R⌉) ⌈R⌉ := by
  have hm := abs_le.mp (h.trans (Int.le_ceil R))
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩

private theorem norm_latticePoint_sq (p : ℤ × ℤ) :
    ‖latticePoint p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [latticePoint, pow_two]

private theorem closedBall_measureReal (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (Metric.closedBall 0 r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm]

end OMA.S_mo_355861

open OMA.S_mo_355861

theorem OMA.solution : type_of% @OMA.S_mo_355861.main := by
  refine ⟨3 * Real.pi, ?_⟩
  intro R hR
  have hR₀ : 0 ≤ R := by linarith
  let s : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-⌈R⌉) ⌈R⌉ ×ˢ Finset.Icc (-⌈R⌉) ⌈R⌉).filter
      (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2))
  have hs (p : ℤ × ℤ) : p ∈ s ↔ ‖latticePoint p‖ ≤ R := by
    change p ∈ (_ : Finset (ℤ × ℤ)).filter _ ↔ _
    rw [Finset.mem_filter, ← norm_latticePoint_sq,
      sq_le_sq₀ (norm_nonneg _) hR₀]
    refine and_iff_right_of_imp fun h => ?_
    exact Finset.mem_product.mpr
      ⟨int_mem_Icc_of_abs_le ((Complex.abs_re_le_norm _).trans h),
        int_mem_Icc_of_abs_le ((Complex.abs_im_le_norm _).trans h)⟩
  let U : Set ℂ := ⋃ p ∈ s, unitSquare p
  have hU : volume U = (latticeCount R : ℝ≥0∞) := volume_union_unitSquare s
  have lower : Metric.closedBall (0 : ℂ) (R - 1) ⊆ U := by
    intro z hz
    let p := nearestLatticePoint z
    have hzP : z ∈ unitSquare p := (mem_unitSquare_iff z p).mpr rfl
    have hdist := dist_le_one_of_mem_unitSquare hzP
    have hp : ‖latticePoint p‖ ≤ R := by
      have ht := dist_triangle (latticePoint p) z 0
      rw [dist_comm (latticePoint p) z, dist_zero_right, dist_zero_right] at ht
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      linarith
    exact mem_iUnion₂.mpr ⟨p, (hs p).mpr hp, hzP⟩
  have upper : U ⊆ Metric.closedBall (0 : ℂ) (R + 1) := by
    intro z hz
    obtain ⟨p, hp, hzP⟩ := mem_iUnion₂.mp hz
    have hdist := dist_le_one_of_mem_unitSquare hzP
    have ht := dist_triangle z (latticePoint p) 0
    rw [dist_zero_right, dist_zero_right] at ht
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [(hs p).mp hp]
  have hUreal : (volume : Measure ℂ).real U = (latticeCount R : ℝ) := by
    simp [measureReal_def, hU]
  have hlo := measureReal_mono (μ := volume) lower (by
    rw [hU]
    exact ENNReal.natCast_ne_top _)
  have hhi := measureReal_mono (μ := volume) upper (by
    rw [Complex.volume_closedBall]
    finiteness)
  rw [closedBall_measureReal _ (by linarith), hUreal] at hlo
  rw [closedBall_measureReal _ (by linarith), hUreal] at hhi
  rw [abs_le]
  have hπ := Real.pi_pos
  have hπR := mul_le_mul_of_nonneg_left hR hπ.le
  constructor <;> nlinarith
