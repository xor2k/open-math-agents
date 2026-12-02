import OMAStatements.S_mo_303340

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace OMA.MO303340

private abbrev H := lp (fun _ : ℕ => ℝ) 2
private abbrev X := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev Target := Lp ℝ ∞ (volume : Measure X)

private noncomputable def e (n : ℕ) : H := lp.single 2 n 1

private lemma separableH : SeparableSpace H := by
  classical
  let f (s : Finset ℕ) (a : s → ℝ) : H := ∑ i, a i • e i
  let S : Set H := ⋃ s : Finset ℕ, range (f s)
  have hS : IsSeparable S := by
    apply IsSeparable.iUnion
    intro s
    apply isSeparable_range
    fun_prop
  have hd : Dense S := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x)
    filter_upwards with s
    apply mem_iUnion.mpr
    refine ⟨s, fun i => x i, ?_⟩
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i hi
    rw [e, ← lp.single_smul]
    simp
  exact hd.isSeparable_iff.mp hS

private lemma inner_e (n : ℕ) (x : H) : ⟪e n, x⟫_ℝ = x n := by
  simp [e, lp.inner_single_left]

private lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private noncomputable def v (n : ℕ) : H := e 0 + e (n + 1)

private lemma norm_v (n : ℕ) : ‖v n‖ = Real.sqrt 2 := by
  have ho : ⟪e 0, e (n + 1)⟫_ℝ = 0 := by
    rw [inner_e]
    exact lp.single_apply_ne 2 (n + 1) 1 (by omega)
  simpa [v, norm_e, one_add_one_eq_two] using
    norm_add_eq_sqrt_iff_real_inner_eq_zero.2 ho

-- Each index occurs on a slab of positive measure.
private noncomputable def index (y : X) : ℕ := ⌊y 0⌋₊

private lemma continuous_coord : Continuous (fun y : X => y 0) := by
  fun_prop

private lemma index_measure_ne_zero (n : ℕ) : volume {y : X | index y = n} ≠ 0 := by
  let U : Set X := (fun y : X => y 0) ⁻¹' Ioo (n : ℝ) (n + 1)
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_coord
  have hn : U.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 => (n : ℝ) + 1 / 2), ?_⟩
    change (n : ℝ) < (n : ℝ) + 1 / 2 ∧ (n : ℝ) + 1 / 2 < (n : ℝ) + 1
    constructor <;> linarith
  have hsub : U ⊆ {y : X | index y = n} := by
    intro y hy
    change (n : ℝ) < y 0 ∧ y 0 < (n : ℝ) + 1 at hy
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hy.1.le)).2 ⟨hy.1.le, hy.2⟩
  exact ((hU.measure_pos volume hn).trans_le (measure_mono hsub)).ne'

private noncomputable def sample (x : H) (y : X) : ℝ := ⟪v (index y), x⟫_ℝ

private lemma memLp_sample (x : H) : MemLp (sample x) ∞ volume := by
  refine memLp_top_of_bound ?_ (Real.sqrt 2 * ‖x‖) ?_
  · exact ((measurable_of_countable (fun n : ℕ => ⟪v n, x⟫_ℝ)).comp
      continuous_coord.measurable.nat_floor).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      simpa only [sample, norm_v] using norm_inner_le_norm (𝕜 := ℝ) (v (index y)) x

private noncomputable def sampleLinear : H →ₗ[ℝ] Target where
  toFun x := (memLp_sample x).toLp (sample x)
  map_add' x z := by
    change (memLp_sample (x + z)).toLp _ =
      (memLp_sample x).toLp _ + (memLp_sample z).toLp _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => inner_add_right _ _ _)
  map_smul' c x := by
    change (memLp_sample (c • x)).toLp _ = c • (memLp_sample x).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => inner_smul_right _ _ _)

private lemma norm_sampleLinear_le (x : H) (C : ℝ) (h : ∀ y, ‖sample x y‖ ≤ C) :
    ‖sampleLinear x‖ ≤ C := by
  have hC := (norm_nonneg _).trans (h (0 : X))
  change ‖(memLp_sample x).toLp (sample x)‖ ≤ C
  rw [Lp.norm_toLp, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound (ae_of_all _ h))

private noncomputable def T : H →L[ℝ] Target :=
  sampleLinear.mkContinuous (Real.sqrt 2) fun x =>
    norm_sampleLinear_le x _ fun y => by
      simpa only [sample, norm_v] using norm_inner_le_norm (𝕜 := ℝ) (v (index y)) x

private lemma le_norm_T (x : H) (n : ℕ) : ‖⟪v n, x⟫_ℝ‖ ≤ ‖T x‖ := by
  have h := ae_le_lpNorm_exponent_top (memLp_sample x)
  obtain ⟨y, hy, hle⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (index_measure_ne_zero n) (ae_restrict_of_ae h)
  change index y = n at hy
  simp only [sample, hy] at hle
  change ‖⟪v n, x⟫_ℝ‖ ≤ ‖(memLp_sample x).toLp (sample x)‖
  rwa [Lp.norm_toLp, toReal_eLpNorm (memLp_sample x).aestronglyMeasurable]

private lemma norm_T : ‖T‖ = Real.sqrt 2 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) ?_
  have hlo := le_norm_T (v 0) 0
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hlo
  have h := hlo.trans (T.le_opNorm (v 0))
  rw [norm_v] at h
  exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) (Real.sqrt_pos.2 (by norm_num))

private lemma norming_v (n : ℕ) : ‖T (v n)‖ = ‖T‖ * ‖v n‖ := by
  refine le_antisymm (T.le_opNorm _) ?_
  have h := le_norm_T (v n) n
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    pow_two, norm_v] at h
  simpa only [norm_T, norm_v] using h

private lemma not_norming_e : ‖T (e 0)‖ ≠ ‖T‖ * ‖e 0‖ := by
  have hb : ‖T (e 0)‖ ≤ 1 := by
    change ‖sampleLinear (e 0)‖ ≤ 1
    apply norm_sampleLinear_le
    intro y
    have hz : e 0 (index y + 1) = 0 := lp.single_apply_ne 2 0 1 (Nat.succ_ne_zero _)
    simp only [sample, v, inner_add_left, inner_e, hz, add_zero]
    simp [e]
  rw [norm_T, norm_e, mul_one]
  exact ne_of_lt (hb.trans_lt ((Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by norm_num)))

private lemma weak_limit : Tendsto (fun n => toWeakSpace ℝ H (v n)) atTop
    (𝓝 (toWeakSpace ℝ H (e 0))) := by
  have hinj : Function.Injective (topDualPairing ℝ H).flip :=
    (separatingDual_iff_injective.mp (inferInstance : SeparatingDual ℝ H))
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ H).flip hinj).2 ?_
  intro l
  let x := (InnerProductSpace.toDual ℝ H).symm l
  -- The coordinates of a square-summable sequence tend to zero, as in mo-158154.
  have hsum : Summable (fun n => ‖x n‖ ^ (2 : ℕ)) := by
    simpa using Memℓp.summable (p := 2) (by norm_num) (lp.memℓp x)
  have hzero : Tendsto (fun n : ℕ => x n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  have hshift := hzero.comp (tendsto_add_atTop_nat 1)
  have he (n : ℕ) : l (e n) = x n := by
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm, inner_e]
  change Tendsto (fun n => l (v n)) atTop (𝓝 (l (e 0)))
  simpa [v, he, Function.comp_def] using tendsto_const_nhds.add hshift (a := x 0)

end OMA.MO303340

open OMA.MO303340 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303340.main) := by
  intro h
  let : SeparableSpace H := separableH
  have hc := h H 1 ∞ (by decide) le_top T
  have hm := hc.mem_of_tendsto weak_limit (Eventually.of_forall fun n =>
    ⟨v n, norming_v n, rfl⟩)
  obtain ⟨x, hx, he⟩ := hm
  have he' : x = e 0 := (toWeakSpace ℝ H).injective he
  exact not_norming_e (he' ▸ hx)
