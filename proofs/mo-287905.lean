import OMAStatements.S_mo_287905
open OMA.S_mo_287905
open Set MeasureTheory MeasureTheory.Measure Filter Topology InnerProductSpace

lemma innerBoundary_eq_pair {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    innerBoundary ε = {ε, 1 - ε} := by
  ext x
  simp only [innerBoundary, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, hx⟩
    rcases le_total x (1 - x) with h | h
    · exact Or.inl (by simpa [boundaryDistance, min_eq_left h] using hx)
    · have h' : 1 - x = ε := by simpa [boundaryDistance, min_eq_right h] using hx
      exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact ⟨⟨hε, by linarith⟩, min_eq_left (by linarith)⟩
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      change min (1 - ε) (1 - (1 - ε)) = ε
      rw [show 1 - (1 - ε) = ε by ring, min_eq_right (by linarith)]

lemma constant_boundary_integral (c : ℝ) :
    Tendsto (fun ε => ∫ _x in innerBoundary ε, |c| ^ 2 ∂hausdorffMeasure 0)
      (𝓝[>] 0) (𝓝 (2 * |c| ^ 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε hε'
  have hne : ε ≠ 1 - ε := by
    intro he
    have hh : ε < 1 / 2 := hε'
    linarith
  have hpair : ({ε, 1 - ε} : Set ℝ) = {ε} ∪ {1 - ε} := by
    ext x
    simp [or_comm]
  have hd : Disjoint ({ε} : Set ℝ) {1 - ε} := Set.disjoint_singleton.mpr hne
  rw [innerBoundary_eq_pair hε hε', integral_const, smul_eq_mul, Measure.real,
    restrict_apply_univ, hpair, measure_union hd (measurableSet_singleton _),
    hausdorffMeasure_zero_singleton, hausdorffMeasure_zero_singleton]
  norm_num

lemma mo287905_measurable_rpow {g : ℝ → ℝ} (hg : Measurable g) (p : ℝ) :
    Measurable (fun x => g x ^ p) := by
  have h : Measurable (fun x : ℝ => x ^ p) := by
    fun_prop
  exact h.comp hg

lemma constant_weight (c r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (ρ : ℝ → ℝ) (ε : ℝ),
      Measurable ρ ∧ 0 < ε ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < ρ x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, boundaryDistance x < ε →
        boundaryDistance x ≤ ρ x ∧ ρ x ≤ 2 * boundaryDistance x) ∧
      (1 - r) * (∫ x in Ioo (0 : ℝ) 1, |c| ^ 2 * ρ x ^ (-r)) < 1 := by
  classical
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ r⁻¹
  let ρ (n : ℕ) : ℝ → ℝ :=
    {x | boundaryDistance x < δ n}.piecewise boundaryDistance (fun _ => a n)
  have hδpos (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have ha (n : ℕ) : 1 ≤ a n := by
    exact Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n)) (inv_nonneg.mpr hr.le)
  have ha_pow (n : ℕ) : a n ^ (-r) = δ n := by
    dsimp [a, δ]
    rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) + 1),
      mul_neg, inv_mul_cancel₀ hr.ne', Real.rpow_neg_one]
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      exact le_add_of_nonneg_right zero_le_one
    exact tendsto_inv_atTop_zero.comp hn
  have hdist {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < boundaryDistance x :=
    lt_min hx.1 (sub_pos.mpr hx.2)
  have hρ (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      boundaryDistance x ≤ ρ n x := by
    by_cases h : boundaryDistance x < δ n
    · simp [ρ, h]
    · have hle : boundaryDistance x ≤ 1 := (min_le_left x (1 - x)).trans hx.2.le
      simpa [ρ, h] using hle.trans (ha n)
  have hρmeas (n : ℕ) : Measurable (ρ n) := by
    have hd : Measurable boundaryDistance := by
      unfold boundaryDistance
      fun_prop
    exact hd.piecewise (measurableSet_lt hd measurable_const) measurable_const
  have hpow : IntervalIntegrable (fun x : ℝ => x ^ (-r)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -r)).symm
  have hreflect : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-r)) volume 0 1 := by
    simpa using (hpow.comp_sub_left 1).symm
  have hbound : IntegrableOn
      (fun x : ℝ => |c| ^ 2 * (x ^ (-r) + (1 - x) ^ (-r))) (Ioo 0 1) := by
    exact IntegrableOn.mono_set ((hpow.1.add hreflect.1).const_mul (|c| ^ 2))
      Ioo_subset_Ioc_self
  have hlim : Tendsto
      (fun n => ∫ x in Ioo (0 : ℝ) 1, |c| ^ 2 * ρ n x ^ (-r)) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Ioo (0 : ℝ) 1))
        (f := fun _ => (0 : ℝ))
        (F := fun n x => |c| ^ 2 * ρ n x ^ (-r))
        (fun x => |c| ^ 2 * (x ^ (-r) + (1 - x) ^ (-r)))
        (fun n => (measurable_const.mul (mo287905_measurable_rpow (hρmeas n) (-r))).aestronglyMeasurable)
        hbound
        (by
          intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hρnonneg : 0 ≤ ρ n x := (hdist hx).le.trans (hρ n hx)
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hρnonneg _))]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          refine (Real.rpow_le_rpow_of_nonpos (hdist hx) (hρ n hx) (neg_nonpos.mpr hr.le)).trans ?_
          rcases le_total x (1 - x) with h | h
          · rw [boundaryDistance, min_eq_left h]
            exact le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
          · rw [boundaryDistance, min_eq_right h]
            exact le_add_of_nonneg_left (Real.rpow_nonneg hx.1.le _))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have he : ∀ᶠ n in atTop, δ n < boundaryDistance x :=
            hδ.eventually (Iio_mem_nhds (hdist hx))
          have hlim' : Tendsto (fun n => |c| ^ 2 * δ n) atTop (𝓝 0) := by
            simpa only [mul_zero] using hδ.const_mul (|c| ^ 2)
          refine hlim'.congr' ?_
          filter_upwards [he] with n hn
          simp [ρ, not_lt.mpr hn.le, ha_pow]))
  have hlim' : Tendsto
      (fun n => (1 - r) * (∫ x in Ioo (0 : ℝ) 1, |c| ^ 2 * ρ n x ^ (-r)))
        atTop (𝓝 0) := by
    simpa using hlim.const_mul (1 - r)
  obtain ⟨n, hn⟩ := (hlim'.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  refine ⟨ρ n, δ n, hρmeas n, hδpos n, ?_, ?_, hn⟩
  · exact fun x hx => (hdist hx).trans_le (hρ n hx)
  · intro x hx hh
    have hEq : ρ n x = boundaryDistance x := by simp [ρ, hh]
    rw [hEq]
    exact ⟨le_rfl, by linarith [hdist hx]⟩

theorem OMA.solution : type_of% @OMA.S_mo_287905.main := by
  intro M
  let c : ℝ := |M| + 1
  refine ⟨fun _ => c, 2 * |c| ^ 2, harmonicOnNhd_const c, ?_,
    constant_boundary_integral c, ?_⟩
  · have hc : 0 ≤ |M| + 1 := by positivity
    dsimp [c]
    rw [abs_of_nonneg hc]
    nlinarith [le_abs_self M, abs_nonneg M, sq_nonneg (|M|)]
  · exact constant_weight c
