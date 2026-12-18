import OMAStatements.S_mo_157615
import Mathlib

open OMA.S_mo_157615 Finset
namespace OMA_Helpers
variable {n : ℕ}

lemma mem_ord {s : Finset (Fin n)} {w : List (Fin n)} :
    w ∈ orderings s ↔ w.Nodup ∧ w.toFinset = s := by
  simp only [orderings, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList, by ext x; simpa using (h.mem_iff (a := x))⟩
  · rintro ⟨h, rfl⟩
    exact (List.perm_ext_iff_of_nodup h (nodup_toList _)).mpr fun x => by simp

lemma cons_ord {s : Finset (Fin n)} {a : Fin n} {w : List (Fin n)} :
    a :: w ∈ orderings s ↔ a ∈ s ∧ w ∈ orderings (s.erase a) := by
  rw [mem_ord, mem_ord, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨ha, hw⟩, rfl⟩
    exact ⟨by simp, hw, by simp [ha]⟩
  · rintro ⟨ha, hw, he⟩
    refine ⟨⟨?_, hw⟩, by rw [he, insert_erase ha]⟩
    simpa using (show a ∉ w.toFinset by rw [he]; simp)

lemma split_sum (s : Finset (Fin n)) (hs : s ≠ ∅) (f : List (Fin n) → Polynomial ℕ) :
    (∑ w ∈ orderings s, f w) = ∑ a ∈ s, ∑ w ∈ orderings (s.erase a), f (a :: w) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun p _ => p.1 :: p.2) ?_ ?_ ?_ (by intros; rfl)
  · intro p hp
    exact cons_ord.mpr (mem_sigma.mp hp)
  · rintro ⟨a,w⟩ _ ⟨b,v⟩ _ h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  · intro w hw
    cases w with
    | nil => exact (hs (mem_ord.mp hw).2.symm).elim
    | cons a w => exact ⟨⟨a,w⟩, mem_sigma.mpr (cons_ord.mp hw), rfl⟩

def valid (d : Bool) (s : Finset (Fin n)) (w : List (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, before d a b → w.idxOf a < w.idxOf b

lemma valid_cons (d : Bool) (s : Finset (Fin n)) (a : Fin n) (ha : a ∈ s)
    (w : List (Fin n)) :
    valid d s (a :: w) ↔ (∀ b ∈ s.erase a, ¬ before d b a) ∧ valid d (s.erase a) w := by
  constructor
  · intro h
    constructor
    · intro b hb e
      simpa using h b (mem_erase.mp hb).2 a ha e
    · intro b hb c hc e
      obtain ⟨nb,mb⟩ := mem_erase.mp hb
      obtain ⟨nc,mc⟩ := mem_erase.mp hc
      simpa [List.idxOf_cons_ne w (Ne.symm nb), List.idxOf_cons_ne w (Ne.symm nc)] using h b mb c mc e
  · rintro ⟨h,g⟩ b hb c hc e
    by_cases nb : b = a
    · subst b
      have nc : a ≠ c := by
        intro he
        subst c
        unfold before at e
        omega
      simp [List.idxOf_cons_ne w nc]
    by_cases nc : c = a
    · subst c
      exact (h b (mem_erase.mpr ⟨nb,hb⟩) e).elim
    simpa [List.idxOf_cons_ne w (Ne.symm nb), List.idxOf_cons_ne w (Ne.symm nc)] using
      g b (mem_erase.mpr ⟨nb,hb⟩) c (mem_erase.mpr ⟨nc,hc⟩) e

lemma valid_all (d : Bool) (w : List (Fin n)) :
    inverseAlternates d w ↔ valid d univ w := by
  constructor
  · intro h a _ b _ e
    rcases e with ⟨e,hd⟩ | ⟨e,hd⟩
    · simpa [hd] using h a b e
    · simpa [hd] using h b a e
  · intro h a b e
    split
    · rename_i hd
      exact h b (mem_univ _) a (mem_univ _) (.inr ⟨e,hd⟩)
    · rename_i hd
      exact h a (mem_univ _) b (mem_univ _) (.inl ⟨e,by simpa using hd⟩)

open scoped Classical

lemma recurrence (i : Bool) (k : ℕ) (s : Finset (Fin n)) (hk : s.card = k)
    (d : Bool) (p : Option (Fin n)) :
    (∑ w ∈ orderings s, if forward d p w ∧ valid i s w then
      (Polynomial.X : Polynomial ℕ) ^ inversions w else 0) = table i k s d p := by
  induction k generalizing s d p with
  | zero =>
    have he := card_eq_zero.mp hk
    subst s
    simp [orderings, List.permutations, forward, valid, inversions, table]
  | succ k ih =>
    have hs : s ≠ ∅ := by intro e; simp [e] at hk
    rw [split_sum s hs, table, if_neg hs]
    refine sum_congr rfl fun a ha => ?_
    have he : (s.erase a).card = k := by rw [card_erase_of_mem ha, hk]; simp
    rw [← ih _ he, mul_sum]
    by_cases h : headOK d p a ∧ (∀ b ∈ s.erase a, ¬ before i b a)
    · rw [if_pos h]
      refine sum_congr rfl fun w hw => ?_
      simp only [forward, valid_cons i s a ha, h.1, eq_true h.2, inversions, (mem_ord.mp hw).2,
        pow_add, mul_ite, mul_zero, true_and]
    · rw [if_neg h]
      refine sum_eq_zero fun w hw => if_neg ?_
      rw [forward, valid_cons i s a ha]
      exact fun e => h ⟨e.1.1,e.2.1⟩

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_157615.main := by
  classical
  intro n d i
  unfold inversionEnumerator
  simp_rw [valid_all]
  exact recurrence i n univ (by simp) d none
