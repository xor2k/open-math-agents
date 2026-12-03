import OMAStatements.S_mo_81728

open OMA.S_mo_81728
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_81728.main := by
  intro p hp hp2
  have hdisjoint : Disjoint (Set.Icc (0 : ℝ) p) (Set.Icc (1 - p) 1) := by
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    have hxp : x ≤ p := hx.2
    have hpx : 1 - p ≤ x := hy.1
    linarith
  have hlength : (1 : ℝ) - (1 - p) = p := by ring
  rw [measure_union hdisjoint measurableSet_Icc]
  simp only [Real.volume_Icc, sub_zero, hlength]
  rw [← ENNReal.ofReal_add hp hp, two_mul]
