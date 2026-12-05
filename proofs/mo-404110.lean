import OMAStatements.S_mo_404110
open OMA.S_mo_404110

lemma mo404110_disk_bound {u : ℂ → ℂ} (hu : Continuous u) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖u z‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp ((isCompact_closedBall (0 : ℂ) 1).image hu).isBounded
  refine ⟨C, fun z hz => hC (u z) ⟨z, ?_, rfl⟩⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hz

lemma mo404110_vanish {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (hv : Continuous v)
    (h : ∀ z : ℂ, z ≠ 0 → z * u z = v z⁻¹) : u = 0 ∧ v = 0 := by
  obtain ⟨A, hA⟩ := mo404110_disk_bound hu.continuous
  obtain ⟨B, hB⟩ := mo404110_disk_bound hv
  have hb : Bornology.IsBounded (Set.range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max A B, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ 1
    · exact (hA z hz).trans (le_max_left A B)
    · have hlarge : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz)
      have hz0 : z ≠ 0 := by
        intro he
        norm_num [he] at hlarge
      have hinv : ‖z⁻¹‖ ≤ 1 := by
        rw [norm_inv, inv_le_one₀ (lt_of_lt_of_le zero_lt_one hlarge)]
        exact hlarge
      have hm : ‖z‖ * ‖u z‖ = ‖v z⁻¹‖ := by
        simpa only [norm_mul] using congrArg norm (h z hz0)
      calc
        ‖u z‖ = 1 * ‖u z‖ := (one_mul _).symm
        _ ≤ ‖z‖ * ‖u z‖ := mul_le_mul_of_nonneg_right hlarge (norm_nonneg _)
        _ = ‖v z⁻¹‖ := hm
        _ ≤ B := hB _ hinv
        _ ≤ max A B := le_max_right A B
  obtain ⟨c, hc⟩ := hu.exists_eq_const_of_bounded hb
  have hc' : ∀ z : ℂ, z ≠ 0 → z * v z = c := by
    intro z hz
    have e := h z⁻¹ (inv_ne_zero hz)
    rw [hc, inv_inv] at e
    simpa [← mul_assoc, mul_inv_cancel₀ hz] using (congrArg (fun w : ℂ => z * w) e).symm
  have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
  have e : (fun z : ℂ => z * v z) = fun _ => c := by
    apply Continuous.ext_on hd (continuous_id.mul hv) continuous_const
    intro z hz
    exact hc' z (by simpa using hz)
  have hc0 : c = 0 := by
    simpa using (congrFun e 0).symm
  constructor
  · rw [hc, hc0]
    rfl
  · apply Continuous.ext_on hd hv continuous_const
    intro z hz
    have hz0 : z ≠ 0 := by simpa using hz
    have hzv := hc' z hz0
    rw [hc0, mul_eq_zero] at hzv
    exact hzv.resolve_left hz0

theorem OMA.solution : type_of% @OMA.S_mo_404110.main := by
  rintro ⟨a, b, f, g, ha, hb, hf, hg, h⟩
  have hab (z : ℂ) (hz : z ≠ 0) : z * a z = (fun w : ℂ => -b w) z⁻¹ := by
    calc
      z * a z = -(z ^ 3 * (-(z ^ 2)⁻¹ * a z)) := by
        field_simp [hz]
      _ = _ := by
        rw [← (h z hz).1]
        dsimp
        field_simp [hz]
  have ha0 := (mo404110_vanish ha hb.continuous.neg hab).1
  have hfg (z : ℂ) (hz : z ≠ 0) :
      z * f z = (fun w : ℂ => w ^ 2 * g w - 1) z⁻¹ := by
    have he := (h z hz).2
    rw [ha0] at he
    simp only [Pi.zero_apply, mul_zero, sub_zero] at he
    calc
      z * f z = z ^ 4 * ((z ^ 3)⁻¹ * f z + (z ^ 4)⁻¹) - 1 := by
        field_simp [hz]
        ring
      _ = _ := by
        rw [← he]
        dsimp
        field_simp [hz]
  have hv : Continuous (fun w : ℂ => w ^ 2 * g w - 1) :=
    ((continuous_id.pow 2).mul hg.continuous).sub continuous_const
  have he := congrFun (mo404110_vanish hf hv hfg).2 0
  norm_num at he
