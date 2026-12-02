import OMAReductions.R_mo_418507_R1
import Mathlib

namespace OMA.R_mo_418507_R1

open OMA.S_mo_418507
open Finset

/-- A nonempty even row in a two-column matrix contains both entries. -/
private lemma full_row {k : ℕ} {S : Finset (Fin k × Fin 2)} {r : Fin k} {c : Fin 2}
    (he : Even (S.filter fun p => p.1 = r).card) (hc : (r, c) ∈ S) :
    ∀ d : Fin 2, (r, d) ∈ S := by
  let row := S.filter fun p => p.1 = r
  let full := ({r} : Finset (Fin k)) ×ˢ (univ : Finset (Fin 2))
  have hsub : row ⊆ full := by
    intro p hp
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hp).2, mem_univ _⟩
  have hfull : full.card = 2 := by simp [full]
  have hle := card_le_card hsub
  have hpos : 0 < row.card := card_pos.mpr ⟨(r, c), mem_filter.mpr ⟨hc, rfl⟩⟩
  change Even row.card at he
  obtain ⟨m, hm⟩ := he
  have heq : row = full := eq_of_subset_of_card_le hsub (by omega)
  intro d
  have hd : (r, d) ∈ full := by simp [full]
  rw [← heq] at hd
  exact (mem_filter.mp hd).1

private lemma card_A_le_choose (k j : ℕ) : (A k 2 (j + j)).card ≤ k.choose j := by
  classical
  have expand : ∀ S ∈ A k 2 (j + j),
      S = S.image Prod.fst ×ˢ (univ : Finset (Fin 2)) := by
    intro S hS
    have hrows := (mem_filter.mp hS).2
    apply Finset.ext
    rintro ⟨r, c⟩
    constructor
    · intro h
      exact mem_product.mpr ⟨mem_image.mpr ⟨(r, c), h, rfl⟩, mem_univ _⟩
    · intro h
      obtain ⟨⟨r', d⟩, hd, hr⟩ := mem_image.mp (mem_product.mp h).1
      change r' = r at hr
      exact hr ▸ full_row (hrows r') hd c
  have hcount : ((univ : Finset (Fin k)).powersetCard j).card = k.choose j := by
    simp [card_powersetCard]
  rw [← hcount]
  refine card_le_card_of_injOn (fun S => S.image Prod.fst) ?_ ?_
  · intro S hS
    change S ∈ A k 2 (j + j) at hS
    have hcard := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hprod : S.card = (S.image Prod.fst).card * 2 := calc
      S.card = (S.image Prod.fst ×ˢ (univ : Finset (Fin 2))).card :=
        congrArg Finset.card (expand S hS)
      _ = _ := by rw [card_product, card_univ, Fintype.card_fin]
    have himage : (S.image Prod.fst).card = j := by omega
    exact mem_powersetCard.mpr ⟨subset_univ _, himage⟩
  · intro S hS T hT h
    change S.image Prod.fst = T.image Prod.fst at h
    calc
      S = S.image Prod.fst ×ˢ (univ : Finset (Fin 2)) := expand S hS
      _ = T.image Prod.fst ×ˢ (univ : Finset (Fin 2)) := by rw [h]
      _ = T := (expand T hT).symm

/-- Fix the second column and vary the support of the first column. -/
private lemma choose_le_card_B {k a b : ℕ} (ha : Even a) (hb : Even b) (hbk : b ≤ k) :
    k.choose a ≤ (B k 2 (a + b)).card := by
  classical
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin k))) (by simpa using hbk)
  let matrix (U : Finset (Fin k)) :=
    (U ×ˢ ({0} : Finset (Fin 2))) ∪ (V ×ˢ ({1} : Finset (Fin 2)))
  have hzero (U : Finset (Fin k)) :
      (matrix U).filter (fun p => p.2 = 0) = U ×ˢ ({0} : Finset (Fin 2)) := by
    ext ⟨r, c⟩
    fin_cases c <;> simp [matrix]
  have hone (U : Finset (Fin k)) :
      (matrix U).filter (fun p => p.2 = 1) = V ×ˢ ({1} : Finset (Fin 2)) := by
    ext ⟨r, c⟩
    fin_cases c <;> simp [matrix]
  have hcount : ((univ : Finset (Fin k)).powersetCard a).card = k.choose a := by
    simp [card_powersetCard]
  rw [← hcount]
  refine card_le_card_of_injOn matrix ?_ ?_
  · intro U hU
    have hcard : U.card = a := (mem_powersetCard.mp hU).2
    apply mem_filter.mpr
    constructor
    · apply mem_powersetCard.mpr
      refine ⟨subset_univ _, ?_⟩
      have hd : Disjoint (U ×ˢ ({0} : Finset (Fin 2))) (V ×ˢ {1}) := by
        rw [disjoint_left]
        intro ⟨r, c⟩
        fin_cases c <;> simp
      change ((U ×ˢ ({0} : Finset (Fin 2))) ∪ (V ×ˢ {1})).card = a + b
      rw [card_union_of_disjoint hd]
      simp only [card_product, card_singleton, mul_one, hcard, hV]
    · intro c
      fin_cases c
      · simpa [hzero, hcard] using ha
      · simpa [hone, hV] using hb
  · intro U _ W _ h
    ext r
    have hmem (T : Finset (Fin k)) : (r, (0 : Fin 2)) ∈ matrix T ↔ r ∈ T := by
      simp [matrix]
    rw [← hmem U, ← hmem W, h]

end OMA.R_mo_418507_R1

theorem OMA.solution : OMA.R_mo_418507_R1.H1 := by
  open OMA.S_mo_418507 OMA.R_mo_418507_R1 in
  intro k i _ hi hk
  obtain ⟨j, rfl⟩ := hi
  refine (card_A_le_choose k j).trans ?_
  by_cases hj : Even j
  · exact choose_le_card_B hj hj (by omega)
  · have hodd : Odd j := Nat.not_even_iff_odd.mp hj
    obtain ⟨m, hm⟩ := hodd
    have hplus : Even (j + 1) := ⟨m + 1, by omega⟩
    have hminus : Even (j - 1) := ⟨m, by omega⟩
    have hchoose : k.choose j ≤ k.choose (j + 1) := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j + 1)
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
    have hsum : (j + 1) + (j - 1) = j + j := by omega
    exact hchoose.trans (hsum ▸ choose_le_card_B hplus hminus (by omega))
