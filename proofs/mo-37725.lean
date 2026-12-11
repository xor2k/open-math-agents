import OMAStatements.S_mo_37725
import Mathlib.Data.Fintype.BigOperators

namespace OMA.Mo37725
open Finset OMA.S_mo_37725

private theorem before_congr {n : ℕ} {a b : Rows n} (i : Fin n)
    (h : ∀ j < i, a j = b j) : before a i = before b i := by
  unfold before
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  by_cases hj : j < i
  · rw [h j hj]
  · simp [hj]

private theorem scan_step {n : ℕ} (g : Rows n) (w : Word g) (t : ℕ) (i : Fin n) :
    scan g w (t + 1) i =
      if i.val = t then unrank (g i) (2 - before (scan g w t) i) (w i).val
      else scan g w t i := by
  rw [scan]

private theorem scan_stable {n : ℕ} (g : Rows n) (w : Word g) (i : Fin n)
    (t : ℕ) (h : i.val < t) : scan g w t i = scan g w (i.val + 1) i := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases he : i.val = t
    · rw [he]
    · rw [scan_step, if_neg he]
      exact ih (by omega)

private theorem scan_row {n : ℕ} (g : Rows n) (w : Word g) (i : Fin n) :
    scan g w n i = unrank (g i) (2 - before (scan g w n) i) (w i).val := by
  have hb : before (scan g w i.val) i = before (scan g w n) i := by
    apply before_congr i
    intro j hj
    exact (scan_stable g w j i.val hj).trans (scan_stable g w j n j.isLt).symm
  rw [scan_stable g w i n i.isLt]
  rw [scan_step, if_pos rfl, hb]

private theorem powersetCard_le_slots {α : Type*} (s : Finset α) (k : ℕ)
    (hk : k ≤ 2) : (s.powersetCard k).card ≤ slots s.card := by
  rw [card_powersetCard]
  have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl | rfl
  · rw [Nat.choose_zero_right]
    exact le_max_left _ _
  · rw [Nat.choose_one_right]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem unrank_eq_iff {n : ℕ} {s : Finset (Fin n)} {k j : ℕ}
    (hj : j < (s.powersetCard k).card) (r : ↥(s.powersetCard k)) :
    unrank s k j = r.val ↔ j = ((s.powersetCard k).equivFin r).val := by
  let e := (s.powersetCard k).equivFin
  simp only [unrank, dif_pos hj]
  change (e.symm ⟨j, hj⟩).val = r.val ↔ j = (e r).val
  constructor
  · intro h
    have he : e.symm ⟨j, hj⟩ = r := Subtype.ext h
    simpa using congrArg (fun x => (e x).val) he
  · intro h
    have he : (⟨j, hj⟩ : Fin (s.powersetCard k).card) = e r := Fin.ext h
    rw [he, e.symm_apply_apply]

private theorem unique_word {n : ℕ} (g r : Rows n) (hr : Cycle g r) :
    ∃! w : Word g, Accept g w ∧ scan g w n = r := by
  let k (i : Fin n) := 2 - before r i
  have hmem (i : Fin n) : r i ∈ (g i).powersetCard (k i) := by
    obtain ⟨hsub, hdeg⟩ := hr.1 i
    exact mem_powersetCard.mpr ⟨hsub, by dsimp [k]; omega⟩
  let rank (i : Fin n) : Fin ((g i).powersetCard (k i)).card :=
    ((g i).powersetCard (k i)).equivFin ⟨r i, hmem i⟩
  let w : Word g := fun i =>
    ⟨(rank i).val, (rank i).isLt.trans_le (powersetCard_le_slots _ _ (by dsimp [k]; omega))⟩
  have hw (i : Fin n) : (w i).val < ((g i).powersetCard (k i)).card :=
    (rank i).isLt
  have hprefix (t : ℕ) : ∀ i : Fin n, i.val < t → scan g w t i = r i := by
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi
      by_cases he : i.val = t
      · have hb : before (scan g w t) i = before r i := by
          apply before_congr i
          intro j hj
          change j.val < i.val at hj
          exact ih j (he ▸ hj)
        rw [scan_step, if_pos he, hb]
        exact (unrank_eq_iff (hw i) ⟨r i, hmem i⟩).2 rfl
      · rw [scan_step, if_neg he]
        exact ih i (by omega)
  have hscan : scan g w n = r := funext fun i => hprefix n i i.isLt
  refine ⟨w, ⟨?_, hscan⟩, ?_⟩
  · change Cycle g (scan g w n) ∧
      ∀ i, (w i).val < ((g i).powersetCard (2 - before (scan g w n) i)).card
    rw [hscan]
    exact ⟨hr, hw⟩
  · rintro u ⟨hu, hscan'⟩
    change Cycle g (scan g u n) ∧
      (∀ i, (u i).val < ((g i).powersetCard (2 - before (scan g u n) i)).card) at hu
    rw [hscan'] at hu
    funext i
    apply Fin.ext
    have hrow := scan_row g u i
    rw [hscan'] at hrow
    exact (unrank_eq_iff (hu.2 i) ⟨r i, hmem i⟩).1 hrow.symm

end OMA.Mo37725

open Finset OMA.S_mo_37725 in
theorem OMA.solution : type_of% @OMA.S_mo_37725.main := by
  classical
  intro n _ g _
  have unique := OMA.Mo37725.unique_word g
  refine ⟨unique, ?_, ?_⟩
  · refine Finset.card_bij (fun w _ => scan g w n) ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.1⟩
    · intro w hw u hu h
      have hw' := (mem_filter.mp hw).2
      have hu' := (mem_filter.mp hu).2
      obtain ⟨v, _, hv⟩ := unique (scan g w n) hw'.1
      exact (hv w ⟨hw', rfl⟩).trans (hv u ⟨hu', h.symm⟩).symm
    · intro r hr
      obtain ⟨w, ⟨hw, he⟩, _⟩ := unique r (mem_filter.mp hr).2
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, he⟩
  · simp only [Fintype.card_pi, Fintype.card_fin]
