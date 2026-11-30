import OMAStatements.S_mo_366466
import Mathlib

namespace OMA.P_mo_366466

/-- Structure constants of the rescaled left-zero band on the 4-dimensional space:
m(e_i, e_j) = e_i / 2, that is m(x, y) = (y_0 + y_1 + y_2 + y_3) / 2 * x. -/
noncomputable def c : Fin 4 → Fin 4 → Fin 4 → ℂ := fun i _ k => if k = i then 1 / 2 else 0

lemma assoc (i j k p : Fin 4) :
    ∑ l, c i j l * c l k p = ∑ l, c j k l * c i l p := by
  simp [c, Fin.sum_univ_four]

lemma special (k p : Fin 4) :
    ∑ i, ∑ j, starRingEnd ℂ (c i j k) * c i j p = if k = p then 1 else 0 := by
  have h2 : starRingEnd ℂ 2 = 2 := map_ofNat _ 2
  fin_cases k <;> fin_cases p <;> simp [c, Fin.sum_univ_four, h2] <;> norm_num

lemma frob (a b i q : Fin 4) :
    ∑ j, starRingEnd ℂ (c i j a) * c j b q =
      ∑ p, c a b p * starRingEnd ℂ (c i q p) := by
  fin_cases a <;> fin_cases i <;> fin_cases q <;> simp [c, Fin.sum_univ_four, mul_comm]

end OMA.P_mo_366466

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366466.main) := by
  intro h
  obtain ⟨u, hu⟩ := h 4 OMA.P_mo_366466.c OMA.P_mo_366466.assoc
    OMA.P_mo_366466.special OMA.P_mo_366466.frob
  have h0 := (hu 0 0).1
  have h1 := (hu 1 0).1
  simp [OMA.P_mo_366466.c, Fin.sum_univ_four] at h0 h1
  rw [h1] at h0
  norm_num at h0
