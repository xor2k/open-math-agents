import OMAStatements.S_mo_413303

open MeasureTheory Set

-- adapted from `lintegral_inv_top` in proofs/mo-250173.lean
private theorem lintegral_Ioo_rpow_eq_top {r t : ℝ} (ht : 0 < t) (hr : r ≤ -1) :
    ∫⁻ z in Ioo (0 : ℝ) t, ENNReal.ofReal (z ^ r) = ⊤ := by
  by_contra h
  apply (not_lt_of_ge hr)
  apply (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact lt_top_iff_ne_top.mpr h
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact Real.rpow_nonneg hz.1.le _

private theorem integrand_lintegral_eq_top {n : ℕ} (hn : 48 < n)
    {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    ∫⁻ z in Icc (-a) a, OMA.S_mo_413303.integrand n B z = ⊤ := by
  let r : ℝ := -(n : ℝ) / 24
  have hn' : (48 : ℝ) < n := by exact_mod_cast hn
  have hr : r ≤ -1 := by dsimp [r]; linarith
  have hB4 : 0 < B ^ 4 := pow_pos hB 4
  let t : ℝ := min a (1 / B ^ 4)
  have ht : 0 < t := lt_min ha (by positivity)
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (-a) a := fun z hz =>
    ⟨(neg_nonpos.mpr ha.le).trans hz.1.le, hz.2.le.trans (min_le_left _ _)⟩
  have hlocal : ∫⁻ z in Ioo (0 : ℝ) t, OMA.S_mo_413303.integrand n B z = ⊤ := by
    -- On this interval the integrand is a positive constant times z to the power r.
    have heq : EqOn (OMA.S_mo_413303.integrand n B)
        (fun z => ENNReal.ofReal ((B ^ 4) ^ r) * ENNReal.ofReal (z ^ r)) (Ioo 0 t) := by
      intro z hz
      have hzB : z * B ^ 4 ≤ 1 :=
        (le_div_iff₀ hB4).mp (hz.2.le.trans (min_le_right _ _))
      unfold OMA.S_mo_413303.integrand
      rw [abs_of_pos hz.1, min_eq_right hzB]
      change ENNReal.ofReal ((z * B ^ 4) ^ r) = _
      rw [mul_comm z (B ^ 4), Real.mul_rpow hB4.le hz.1.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hB4.le _)]
    rw [setLIntegral_congr_fun measurableSet_Ioo heq,
      lintegral_const_mul _ (by fun_prop), lintegral_Ioo_rpow_eq_top ht hr]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hB4 r)).ne'
  exact top_unique (hlocal ▸ lintegral_mono_set hsub)

theorem OMA.solution : type_of% @OMA.S_mo_413303.main := by
  intro n hn B hB
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  constructor
  · intro q hq
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hq : 0 < q)
    exact integrand_lintegral_eq_top hn hBpos (by positivity)
  · apply ENNReal.sum_eq_top.mpr
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (Nat.one_le_floor_iff _).mpr ?_⟩, ?_⟩
    · exact one_le_pow₀ hB
    · rw [integrand_lintegral_eq_top hn hBpos (by positivity)]
      simp
