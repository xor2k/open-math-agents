import OMAStatements.S_mo_126994
import Mathlib

open MeasureTheory

namespace OMA.P126994

lemma map_univ (μ : Measure Bool) :
    Measure.map (fun _ : Bool => ()) μ Set.univ = μ Set.univ := by
  rw [Measure.map_apply (measurable_const) MeasurableSet.univ]
  simp

lemma univ_split (μ : Measure Bool) : μ Set.univ = μ {true} + μ {false} := by
  have : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b; cases b <;> simp
  rw [this, measure_union (by simp) (MeasurableSet.singleton _)]

lemma map_dirac (b : Bool) :
    Measure.map (fun _ : Bool => ()) (Measure.dirac b) = Measure.dirac () := by
  exact Measure.map_dirac' (f := fun _ : Bool => ()) measurable_const b

end OMA.P126994

theorem OMA.solution : type_of% @OMA.S_mo_126994.main := by
  intro H
  have h := H Bool Unit (fun _ => ()) measurable_const
  rcases h with ⟨L, hL⟩ | ⟨R, hR⟩
  · -- left adjoint
    have h1 : L (Measure.dirac ()) ≤ Measure.dirac true := by
      rw [hL]; rw [OMA.P126994.map_dirac]
    have h2 : L (Measure.dirac ()) ≤ Measure.dirac false := by
      rw [hL]; rw [OMA.P126994.map_dirac]
    have h3 : Measure.dirac () ≤ Measure.map (fun _ : Bool => ()) (L (Measure.dirac ())) :=
      hL.le_u_l _
    have a := (Measure.le_iff'.1 h1) {false}
    have b := (Measure.le_iff'.1 h2) {true}
    have c := (Measure.le_iff'.1 h3) Set.univ
    rw [OMA.P126994.map_univ, OMA.P126994.univ_split] at c
    simp at a b c
    rw [a, b] at c
    simp at c
  · -- right adjoint
    have h1 : Measure.dirac true ≤ R (Measure.dirac ()) := by
      rw [← hR, OMA.P126994.map_dirac]
    have h2 : Measure.dirac false ≤ R (Measure.dirac ()) := by
      rw [← hR, OMA.P126994.map_dirac]
    have h3 : Measure.map (fun _ : Bool => ()) (R (Measure.dirac ())) ≤ Measure.dirac () :=
      hR.l_u_le _
    have a := (Measure.le_iff'.1 h1) {true}
    have b := (Measure.le_iff'.1 h2) {false}
    have c := (Measure.le_iff'.1 h3) Set.univ
    rw [OMA.P126994.map_univ, OMA.P126994.univ_split] at c
    simp at a b c
    have := add_le_add a b
    have := this.trans c
    norm_num at this
