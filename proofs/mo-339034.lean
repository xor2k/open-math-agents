import OMAStatements.S_mo_339034
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory OMA.S_mo_339034

namespace BoxVolume

variable {n d : ℕ} (b : Fin n → Fin d → ℝ)

private lemma box_eq (i : Fin n) :
    anchoredBox b i = Set.Icc 0 (b i) :=
  Set.pi_univ_Icc (0 : Fin d → ℝ) (b i)

private lemma inter_eq {S : Finset (Fin n)} (hS : S.Nonempty) :
    (⋂ i ∈ S, anchoredBox b i) = Set.Icc 0 (boxInf b S) := by
  ext x
  simp only [box_eq, Set.mem_iInter, Set.mem_Icc]
  constructor
  · intro hx
    refine ⟨(hx hS.choose hS.choose_spec).1, fun j => ?_⟩
    rw [boxInf, dif_pos hS, Finset.le_inf'_iff]
    exact fun i hi => (hx i hi).2 j
  · rintro ⟨hx, h⟩ i hi
    refine ⟨hx, fun j => ?_⟩
    have hj := h j
    rw [boxInf, dif_pos hS, Finset.le_inf'_iff] at hj
    exact hj i hi

end BoxVolume

open BoxVolume

theorem OMA.solution : type_of% @OMA.S_mo_339034.main := by
  intro n d b hb
  have hm (i : Fin n) (_ : i ∈ Finset.univ) : MeasurableSet (anchoredBox b i) := by
    rw [box_eq]
    exact measurableSet_Icc
  have hf (i : Fin n) (_ : i ∈ Finset.univ) : volume (anchoredBox b i) ≠ ⊤ := by
    rw [box_eq]
    exact isCompact_Icc.measure_lt_top.ne
  have h := measureReal_biUnion_eq_sum_powerset hm hf
  simp only [Finset.mem_univ, Set.iUnion_true, measureReal_def] at h
  rw [h]
  refine Finset.sum_congr ?_ ?_
  · ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty, and_comm]
  · intro S hS
    have hs := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    have hpos : 0 ≤ boxInf b S := by
      intro j
      rw [boxInf, dif_pos hs, Finset.le_inf'_iff]
      exact fun i _ => hb i j
    rw [inter_eq b hs, Real.volume_Icc_pi_toReal hpos]
    simp
