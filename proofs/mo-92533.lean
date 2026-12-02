import OMAStatements.S_mo_92533
import Mathlib

namespace OMA.H92533

instance sub1 : Subsingleton (OMA.S_mo_92533.Rot 1) := by
  constructor
  intro a b
  apply Subtype.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  have ha := a.2
  have hb := b.2
  rw [Matrix.mem_specialOrthogonalGroup_iff] at ha hb
  have da := ha.2
  have db := hb.2
  rw [Matrix.det_unique] at da db
  exact da.trans db.symm

instance inv1 : (MeasureTheory.Measure.dirac (1 : OMA.S_mo_92533.Rot 1)).IsMulLeftInvariant := by
  constructor
  intro g
  rw [MeasureTheory.Measure.map_dirac' (by fun_prop)]
  congr 1
  exact Subsingleton.elim _ _

end OMA.H92533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92533.main) := by
  intro h
  have := h 1 Nat.one_pos (MeasureTheory.Measure.dirac 1) (fun _ => 0)
    (MeasureTheory.integrable_zero _ _ _) (by
      intro ε hε
      refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
      simp [OMA.S_mo_92533.radial, hε]) 0
  apply this
  simp [OMA.S_mo_92533.fourier]
