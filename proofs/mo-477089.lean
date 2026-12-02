import OMAStatements.S_mo_477089
import Mathlib

namespace H477

def Lk (k : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | k ∣ z.1 + 2 * z.2}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by simp only [Prod.fst_add, Prod.snd_add]; linarith⟩
  neg_mem' := by
    rintro a ⟨c, hc⟩
    exact ⟨-c, by simp only [Prod.fst_neg, Prod.snd_neg]; linarith⟩

lemma memLk (k : ℤ) (z : ℤ × ℤ) : z ∈ Lk k ↔ k ∣ z.1 + 2 * z.2 := Iff.rfl

end H477

theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  constructor
  · refine ⟨H477.Lk 5, fun z => ?_⟩
    have hr : (z.1 + 2 * z.2) % 5 = 0 ∨ (z.1 + 2 * z.2) % 5 = 1 ∨ (z.1 + 2 * z.2) % 5 = 2 ∨
      (z.1 + 2 * z.2) % 5 = 3 ∨ (z.1 + 2 * z.2) % 5 = 4 := by omega
    have key : ∃ p ∈ OMA.S_mo_477089.plus, (5:ℤ) ∣ (z.1 - p.1) + 2 * (z.2 - p.2) := by
      rcases hr with h|h|h|h|h
      · exact ⟨(0,0), by decide, by simp; omega⟩
      · exact ⟨(1,0), by decide, by simp; omega⟩
      · exact ⟨(0,1), by decide, by simp; omega⟩
      · exact ⟨(0,-1), by decide, by simp; omega⟩
      · exact ⟨(-1,0), by decide, by simp; omega⟩
    clear hr
    obtain ⟨p, hp, hd⟩ := key
    refine ⟨(z - p, p), ⟨by simpa [H477.memLk] using hd, hp, by simp⟩, ?_⟩
    rintro ⟨⟨a, b⟩, p'⟩ ⟨h1, h2, h3⟩
    simp only [H477.memLk] at h1
    subst h3
    simp only [OMA.S_mo_477089.plus, Finset.mem_insert, Finset.mem_singleton] at hp h2
    simp only [Prod.fst_add, Prod.snd_add] at hd
    rcases h2 with rfl|rfl|rfl|rfl|rfl <;> rcases hp with rfl|rfl|rfl|rfl|rfl <;>
      first | (exfalso; revert hd h1; simp; omega) | simp
  · refine ⟨H477.Lk 7, fun z => ?_⟩
    have key : ∃ p ∈ OMA.S_mo_477089.rosette, (7:ℤ) ∣ (z.1 - p.1) + 2 * (z.2 - p.2) := by
      have hr : (z.1 + 2 * z.2) % 7 = 0 ∨ (z.1 + 2 * z.2) % 7 = 1 ∨ (z.1 + 2 * z.2) % 7 = 2 ∨
        (z.1 + 2 * z.2) % 7 = 3 ∨ (z.1 + 2 * z.2) % 7 = 4 ∨ (z.1 + 2 * z.2) % 7 = 5 ∨
        (z.1 + 2 * z.2) % 7 = 6 := by omega
      rcases hr with h|h|h|h|h|h|h
      · exact ⟨(0,0), by decide, by simp; omega⟩
      · exact ⟨(1,0), by decide, by simp; omega⟩
      · exact ⟨(0,1), by decide, by simp; omega⟩
      · exact ⟨(1,1), by decide, by simp; omega⟩
      · exact ⟨(-1,-1), by decide, by simp; omega⟩
      · exact ⟨(0,-1), by decide, by simp; omega⟩
      · exact ⟨(-1,0), by decide, by simp; omega⟩
    obtain ⟨p, hp, hd⟩ := key
    refine ⟨(z - p, p), ⟨by simpa [H477.memLk] using hd, hp, by simp⟩, ?_⟩
    rintro ⟨⟨a, b⟩, p'⟩ ⟨h1, h2, h3⟩
    simp only [H477.memLk] at h1
    subst h3
    simp only [OMA.S_mo_477089.rosette, Finset.mem_insert, Finset.mem_singleton] at hp h2
    simp only [Prod.fst_add, Prod.snd_add] at hd
    rcases h2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (exfalso; revert hd h1; simp; omega) | simp
