import OMAStatements.S_mo_219186
open OMA.S_mo_219186
open MeasureTheory Filter Set
open scoped ENNReal Topology

lemma OMA.cell_averages (n : ℕ) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    averages n x = 1 := by
  classical
  have hd : 0 < (n : ℝ) + 1 := by positivity
  let y : ℝ := x * ((n : ℝ) + 1)
  have hy : 0 ≤ y := mul_nonneg hx.1 hd.le
  have hylt : y < (n : ℝ) + 1 := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hx.2 hd
  let k : Fin (n + 1) := ⟨⌊y⌋₊, (Nat.floor_lt hy).2 (by exact_mod_cast hylt)⟩
  have hk : x ∈ part n k :=
    ⟨(div_le_iff₀ hd).2 (Nat.floor_le hy), (lt_div_iff₀ hd).2 (Nat.lt_floor_add_one y)⟩
  have huniq (a : Fin (n + 1)) (ha : x ∈ part n a) : a = k := by
    apply Fin.ext
    change a.val = ⌊y⌋₊
    have ha₁ : (a.val : ℝ) ≤ y := (div_le_iff₀ hd).1 ha.1
    have ha₂ : y < (a.val : ℝ) + 1 := (lt_div_iff₀ hd).1 ha.2
    have hle : a.val ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy).2 ha₁
    have hlt : ⌊y⌋₊ < a.val + 1 := (Nat.floor_lt hy).2 (by exact_mod_cast ha₂)
    omega
  unfold averages
  rw [Finset.sum_eq_single k]
  · have hval : u ⟨n, k⟩ x = (n : ℝ) + 1 := indicator_of_mem hk _
    rw [hval, div_mul_cancel₀ _ hd.ne']
  · intro a _ ha
    have hval : u ⟨n, a⟩ x = 0 := indicator_of_notMem (fun h => ha (huniq a h)) _
    rw [hval, mul_zero]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_219186.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact measurable_const.indicator measurableSet_Ico
  · intro ε hε
    have hlevel : Tendsto (Sigma.fst : Index → ℕ) (comap Sigma.fst atTop) atTop :=
      map_comap_le
    have hcast : Tendsto (fun i : Index => (i.1 : ℝ)) (comap Sigma.fst atTop) atTop :=
      tendsto_natCast_atTop_atTop.comp hlevel
    have hden : Tendsto (fun i : Index => (i.1 : ℝ) + 1)
        (comap Sigma.fst atTop) atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [tendsto_atTop.1 hcast b] with i hi
      linarith
    have hinv : Tendsto (fun i : Index => ((i.1 : ℝ) + 1)⁻¹)
        (comap Sigma.fst atTop) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    have hbound : Tendsto (fun i : Index => ENNReal.ofReal (((i.1 : ℝ) + 1)⁻¹))
        (comap Sigma.fst atTop) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hinv
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      exact (not_lt_of_ge (zero_le : 0 ≤ a) ha).elim
    · intro a ha
      filter_upwards [(tendsto_order.1 hbound).2 a ha] with i hi
      refine lt_of_le_of_lt ?_ hi
      calc
        unitMeasure {x | ε ≤ edist (u i x) 0} ≤ unitMeasure (part i.1 i.2) := by
          apply measure_mono
          intro x hx
          by_contra hpart
          have hzero : u i x = 0 := indicator_of_notMem hpart _
          change ε ≤ edist (u i x) (0 : ℝ) at hx
          rw [hzero, edist_self] at hx
          exact (not_le_of_gt hε) hx
        _ ≤ volume (part i.1 i.2) := Measure.le_iff'.mp Measure.restrict_le_self _
        _ = ENNReal.ofReal (((i.1 : ℝ) + 1)⁻¹) := by
          rw [part, Real.volume_Ico]
          congr 1
          rw [← sub_div]
          simp [one_div]
  · exact OMA.cell_averages
  · intro J l hl j h
    have hlim := h 1 (by norm_num)
    obtain ⟨i, hi⟩ := ((tendsto_order.1 hlim).2 1 (by norm_num)).exists
    have hsubset : Ico (0 : ℝ) 1 ⊆ {x | (1 : ℝ≥0∞) ≤ edist (averages (j i) x) 0} := by
      intro x hx
      change (1 : ℝ≥0∞) ≤ edist (averages (j i) x) 0
      rw [OMA.cell_averages (j i) x hx, edist_dist, Real.dist_eq]
      norm_num
    have hone : unitMeasure (Ico (0 : ℝ) 1) = 1 := by
      rw [unitMeasure, Measure.restrict_apply measurableSet_Ico, inter_self, Real.volume_Ico]
      norm_num
    have hge := measure_mono (μ := unitMeasure) hsubset
    rw [hone] at hge
    exact (not_lt_of_ge hge) hi
