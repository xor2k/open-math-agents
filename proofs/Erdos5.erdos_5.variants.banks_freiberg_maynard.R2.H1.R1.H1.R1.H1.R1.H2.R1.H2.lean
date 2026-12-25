import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @MonMothma1ABY
/-!
# A bound on the number of occupied blocks

For @bigdegenenergy's #367808, following the deduction of Theorem 4.3(i)
in Section 4.2 of Banks, Freiberg and Maynard (arXiv:1404.5094).
-/

open Finset

/-- Every element except the first of its colour is the larger endpoint
of a monochromatic pair. This works for any number of colours. -/
private theorem block_bound {α β : Type*} [LinearOrder α] [DecidableEq β]
    (col : α → β) (S : Finset α) :
    S.card ≤ (S.image col).card +
      ((S ×ˢ S).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2).card := by
  let P := (S ×ˢ S).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2
  let T := S \ P.image Prod.snd
  have first (x) (hx : x ∈ T) (y) (hy : y ∈ T) (he : col x = col y) : x ≤ y := by
    refine le_of_not_gt fun h => (mem_sdiff.mp hx).2 ?_
    exact mem_image.mpr ⟨(y, x), mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_sdiff.mp hy).1, (mem_sdiff.mp hx).1⟩, h, he.symm⟩, rfl⟩
  have hinj : Set.InjOn col (↑T) := fun x hx y hy he =>
    le_antisymm (first x hx y hy he) (first y hy x hx he.symm)
  have hT : T.card ≤ (S.image col).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card (image_mono col sdiff_subset)
  have hs : S ⊆ T ∪ P.image Prod.snd := by
    intro x hx
    by_cases h : x ∈ P.image Prod.snd
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hT card_image_le))

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro k col S h
  by_contra! hc
  have one : (S.image col).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact hc i hi j hj
  exact (not_lt_of_ge ((block_bound col S).trans (Nat.add_le_add_right one _))) h

