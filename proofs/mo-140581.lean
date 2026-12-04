import OMAStatements.S_mo_140581

open OMA.S_mo_140581
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_140581.main := by
  intro h
  let L : ℝ → Set (ℝ × ℝ) := fun y => Set.univ ×ˢ {y}
  have hL (y : ℝ) : MeasurableSet (L y) :=
    MeasurableSet.univ.prod (measurableSet_singleton y)
  have hv : volume (L 1) = 0 := by
    change (volume.prod volume) (Set.univ ×ˢ ({1} : Set ℝ)) = 0
    rw [Measure.prod_prod]
    simp
  have hm (y : ℝ) :
      (Measure.map (fun x : ℝ => (x, y))
        (volume.restrict (Set.Icc (0 : ℝ) 1))) (L y) = 1 := by
    rw [Measure.map_apply (by fun_prop) (hL y)]
    have hp : (fun x : ℝ => (x, y)) ⁻¹' L y = Set.univ := by
      ext x
      simp [L]
    rw [hp]
    simp [Real.volume_Icc]
  let : IsFiniteMeasure seg1 := ⟨by
    rw [seg1, Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp [Real.volume_Icc]⟩
  have hpre :
      L 0 ×ˢ L 1 ⊆ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) ⁻¹' L 1 := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp [L] at hp ⊢
    simp [hp.1, hp.2]
  have hc : conv (L 1) = 0 := h hv
  have hle : (1 : ENNReal) ≤ conv (L 1) := by
    rw [conv, Measure.map_apply (by fun_prop) (hL 1)]
    calc
      1 = (seg0.prod seg1) (L 0 ×ˢ L 1) := by
        rw [Measure.prod_prod, seg0, seg1, hm, hm, one_mul]
      _ ≤ _ := measure_mono hpre
  rw [hc] at hle
  exact one_ne_zero (le_antisymm hle zero_le)
