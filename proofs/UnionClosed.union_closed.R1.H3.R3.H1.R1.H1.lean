import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3_H1_R1
import Mathlib

/-! Adjoining the empty set preserves every element's occurrence filter. -/

open Finset

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1.H1 := by
  intro h m A _ hclosed hsizes hthree hcount
  let B : Finset (Finset (Fin m)) := insert ∅ A
  have hsub : A ⊆ B := subset_insert _ _
  have hcard : A.card ≤ B.card := card_le_card hsub
  have hBclosed : UnionClosed.IsUnionClosed B := by
    intro X hX Y hY
    rcases mem_insert.mp hX with rfl | hX
    · simpa only [empty_union] using hY
    · rcases mem_insert.mp hY with rfl | hY
      · simpa only [union_empty] using (hsub hX : X ∈ B)
      · exact hsub (hclosed X hX Y hY)
  have hBsizes : ∀ X ∈ B, X.card ≠ 1 ∧ X.card ≠ 2 := by
    intro X hX
    rcases mem_insert.mp hX with rfl | hX
    · simp
    · exact hsizes X hX
  obtain ⟨X, hX, hXcard⟩ := hthree
  have hfilter (i : Fin m) : B.filter (fun Y => i ∈ Y) = A.filter (fun Y => i ∈ Y) := by
    simp [B, filter_insert]
  have hBcount :
      2 * ((univ.image (fun i : Fin m => B.filter (fun Y => i ∈ Y))).erase ∅).card < B.card := by
    simpa only [hfilter] using hcount.trans_le hcard
  obtain ⟨i, hi⟩ := h m B (mem_insert_self _ _) hBclosed hBsizes ⟨X, hsub hX, hXcard⟩ hBcount
  rw [hfilter i] at hi
  have hnat : A.card ≤ 2 * (A.filter (fun Y => i ∈ Y)).card := hcard.trans hi
  have hrat : (A.card : ℚ) ≤ 2 * (A.filter (fun Y => i ∈ Y)).card := by exact_mod_cast hnat
  exact ⟨i, by linarith⟩
