import OMAStatements.S_mo_397598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397598.main := by
  intro G _ _ c h
  refine ⟨fun x y => ?_, fun b x => ?_⟩
  · have h1 : ∑ z, (c x y + c (x+y) z) = ∑ z, (c y z + c x (y+z)) :=
      Finset.sum_congr rfl fun z _ => h x y z
    have h2 : ∑ z, c x (y+z) = ∑ z, c x z :=
      Equiv.sum_comp (Equiv.addLeft y) (fun z => c x z)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    simp only [OMA.S_mo_397598.row]
    linarith
  · have h2 : ∑ z, b (x+z) = ∑ z, b z :=
      Equiv.sum_comp (Equiv.addLeft x) (fun z => b z)
    simp only [OMA.S_mo_397598.row, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
