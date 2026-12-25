import OMAStatements.S_mo_472727
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_472727.main := by
  intro C _ _ I _ X Y A B ι π κ q f d hX hY horth hd
  have key : ∀ i, ι i ≫ f = d i ≫ κ i := by
    intro i
    have h1 : ι i ≫ f = ∑ j, (ι i ≫ f ≫ q j) ≫ κ j := by
      calc ι i ≫ f = (ι i ≫ f) ≫ 𝟙 Y := (Category.comp_id _).symm
        _ = ∑ j, (ι i ≫ f ≫ q j) ≫ κ j := by
          rw [← hY, Preadditive.comp_sum]
          simp only [Category.assoc]
    rw [h1, Finset.sum_eq_single i]
    · rw [hd]
    · intro j _ hj
      rw [horth i j (Ne.symm hj) (ι i ≫ f ≫ q j), Limits.zero_comp]
    · intro h
      exact absurd (Finset.mem_univ i) h
  refine ⟨key, ?_⟩
  calc f = 𝟙 X ≫ f := (Category.id_comp f).symm
    _ = ∑ i, π i ≫ d i ≫ κ i := by
      rw [← hX, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Category.assoc, key i]
