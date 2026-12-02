import OMAStatements.S_mo_59634
import Mathlib

namespace OMA.P59634
open OMA.S_mo_59634 MeasureTheory

lemma bal_iff (x : Fin 3 → ℝ) : balanced (id : Fin 3 → Fin 3) x ↔ x 2 = x 0 ∧ x 0 = x 1 ∧ x 1 = x 2 := by
  unfold balanced
  simp only [id, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ t
    fin_cases t
    · exact h0
    · exact h1
    · exact h2

lemma vol_eq : (volume : Measure (Fin 1 → ℝ)).real (region (id : Fin 3 → Fin 3) (fun _ : Fin 1 => (0 : Fin 3))) = 1 := by
  have : region (id : Fin 3 → Fin 3) (fun _ : Fin 1 => (0 : Fin 3)) = Set.Icc (0 : Fin 1 → ℝ) 1 := by
    ext y
    simp only [region, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, hb, hy⟩
      have h0 : x 0 ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1 0, hx.2 0⟩
      constructor
      · intro i; rw [← hy i]; exact h0.1
      · intro i; rw [← hy i]; exact h0.2
    · intro hy
      refine ⟨fun _ => y 0, ⟨fun _ => hy.1 0, fun _ => hy.2 0⟩, ?_, ?_⟩
      · rw [bal_iff]; simp
      · intro i; rw [Subsingleton.elim i 0]
  rw [this]
  simp [Measure.real, Real.volume_Icc_pi]


lemma free_ok : freeCoordinates (id : Fin 3 → Fin 3) (fun _ : Fin 1 => (0 : Fin 3)) := by
  refine ⟨fun a b _ => Subsingleton.elim a b, fun y => ?_⟩
  refine ⟨fun _ => y 0, ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [bal_iff]; simp
  · rw [Subsingleton.elim i 0]
  · rintro x ⟨hb, hy⟩
    rw [bal_iff] at hb
    have h0 := hy 0
    funext j
    fin_cases j
    · simpa using h0
    · show x 1 = y 0
      rw [← h0]; exact hb.2.1.symm
    · show x 2 = y 0
      rw [← h0]; exact hb.1

end OMA.P59634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59634.main) := by
  intro h
  have := h 3 3 id Function.surjective_id (fun _ : Fin 1 => (0 : Fin 3)) OMA.P59634.free_ok
  rw [OMA.P59634.vol_eq] at this
  norm_num at this
  have hpi := Real.pi_lt_d2
  have hpos := Real.pi_pos
  rw [div_le_one (by positivity)] at this
  norm_num at hpi
  linarith
