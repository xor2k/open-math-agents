import OMAStatements.S_mo_240051

open MeasureTheory Set OMA.S_mo_240051
open scoped unitInterval

private theorem unitIntervalVolumeOpenPos : (volume : Measure I).IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  -- Even at an endpoint, the ambient neighborhood meets the open interval.
  have hxClosure : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact x.property
  have hNonempty : (V ∩ Ioo (0 : ℝ) 1).Nonempty :=
    mem_closure_iff.mp hxClosure V hV hx
  rw [unitInterval.volume_apply, image_preimage_eq_inter_range, Subtype.range_coe]
  exact ne_of_gt (((hV.inter isOpen_Ioo).measure_pos volume hNonempty).trans_le
    (measure_mono (inter_subset_inter_right V Ioo_subset_Icc_self)))

private theorem d_eq_measureReal (f g : I ≃ₜ I) :
    d f g = (volume : Measure I).real {x | f x ≠ g x} :=
  congrArg ENNReal.toReal unitInterval.volume_apply.symm

theorem OMA.solution : type_of% @OMA.S_mo_240051.main := by
  simp only [d_eq_measureReal]
  refine ⟨fun _ _ => measureReal_nonneg, ?_, ?_, ?_⟩
  · intro f g
    constructor
    · intro h
      let := unitIntervalVolumeOpenPos
      have hopen : IsOpen {x | f x ≠ g x} := isOpen_ne_fun f.continuous g.continuous
      rw [measureReal_eq_zero_iff] at h
      have hempty := hopen.eq_empty_of_measure_zero h
      apply Homeomorph.ext
      intro x
      by_contra hne
      have hx : x ∈ {y | f y ≠ g y} := hne
      simp only [hempty, mem_empty_iff_false] at hx
    · rintro rfl
      simp
  · intro f g
    rw [show {x | f x ≠ g x} = {x | g x ≠ f x} from Set.ext fun _ => ne_comm]
  · intro f g h
    have hsub : {x | f x ≠ h x} ⊆ {x | f x ≠ g x} ∪ {x | g x ≠ h x} := by
      intro x hx
      by_cases hfg : f x = g x
      · exact Or.inr fun hgh => hx (hfg.trans hgh)
      · exact Or.inl hfg
    -- As in mo-200503, apply monotonicity and then subadditivity.
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
