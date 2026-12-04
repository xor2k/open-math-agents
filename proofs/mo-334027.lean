import OMAStatements.S_mo_334027
open OMA.S_mo_334027
open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334027.main) := by
  intro h
  have hrep (x : ℝ) : rep 0 (fun _ => 1) x = x := by
    simp [rep, intervalIntegral.integral_const]
  have hv : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) := by
    exact integrableOn_const measure_Icc_lt_top.ne
  have hae : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      rep 0 (fun _ => 1) x ∈ Ioi 0 := by
    simp only [hrep, mem_Ioi]
    rw [ae_iff]
    simp only [not_lt]
    change volume.restrict (Icc (0 : ℝ) 1) (Iic 0) = 0
    rw [Measure.restrict_apply measurableSet_Iic]
    apply measure_mono_null _ (measure_singleton (0 : ℝ))
    rintro x ⟨hx, hx'⟩
    exact le_antisymm hx hx'.1
  have hzero := (h (Ioi 0) isOpen_Ioi 0 (fun _ => 1) hv hae).1
  simp [hrep] at hzero
