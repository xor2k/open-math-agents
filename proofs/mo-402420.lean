import OMAStatements.S_mo_402420
import Mathlib

namespace OMA.Helper402420
open OMA.S_mo_402420

theorem omit_eq (a0 : Rat) (z : Rat) : ∀ ps : List (Rat × Rat), (∀ p ∈ ps, p.1 ≠ a0) →
    mlOmit a0 ps z = mlSum ps z
  | [], _ => by simp [mlOmit, mlSum]
  | (a, c) :: ps, h => by
    have ha : a ≠ a0 := h (a, c) (by simp)
    have := omit_eq a0 z ps (fun p hp => h p (by simp [hp]))
    simp [mlOmit, mlSum, ha, this]

theorem split (z : Rat) : ∀ ps : List (Rat × Rat), distinctPoles ps →
    ∀ a0 c0 : Rat, (a0, c0) ∈ ps → mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z
  | [], _, a0, c0, hm => by simp at hm
  | (a, c) :: ps, hd, a0, c0, hm => by
    obtain ⟨h1, h2⟩ := hd
    by_cases ha : a = a0
    · subst ha
      have hc : c = c0 := by
        rcases List.mem_cons.mp hm with h | h
        · have := congrArg Prod.snd h; simp at this; exact this.symm
        · exact absurd rfl (h1 _ h)
      subst hc
      simp [mlOmit, mlSum, omit_eq a z ps h1]
    · have hm' : (a0, c0) ∈ ps := by
        rcases List.mem_cons.mp hm with h | h
        · have := congrArg Prod.fst h; simp at this; exact absurd this.symm ha
        · exact h
      have := split z ps h2 a0 c0 hm'
      simp [mlOmit, mlSum, ha, this]
      try ring

theorem dot_nonneg : ∀ g : Nat, ∀ h : Fin g → Int, 0 ≤ dotG g h h
  | 0, h => by simp [dotG]
  | k + 1, h => by
    simp only [dotG]
    have := dot_nonneg k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    nlinarith [mul_self_nonneg (h ⟨k, Nat.lt_succ_self k⟩)]

theorem dot_zero_iff : ∀ g : Nat, ∀ h : Fin g → Int, dotG g h h = 0 ↔ ∀ i : Fin g, h i = 0
  | 0, h => by simp [dotG]
  | k + 1, h => by
    simp only [dotG]
    have ih := dot_zero_iff k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hn := dot_nonneg k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hs := mul_self_nonneg (h ⟨k, Nat.lt_succ_self k⟩)
    constructor
    · intro e
      have e1 : h ⟨k, Nat.lt_succ_self k⟩ * h ⟨k, Nat.lt_succ_self k⟩ = 0 := by linarith
      have e2 := ih.mp (by linarith)
      intro i
      rcases i with ⟨i, hi⟩
      by_cases hik : i = k
      · subst hik; exact mul_self_eq_zero.mp e1
      · exact e2 ⟨i, by omega⟩
    · intro H
      rw [H, ih.mpr (fun i => H _)]
      simp

theorem dot_of_zero : ∀ g : Nat, ∀ h ω : Fin g → Int, (∀ i, h i = 0) → dotG g h ω = 0
  | 0, _, _, _ => by simp [dotG]
  | k + 1, h, ω, H => by
    simp only [dotG]
    rw [H, dot_of_zero k _ _ (fun i => H _)]
    simp

end OMA.Helper402420

open OMA.S_mo_402420 OMA.Helper402420 in
theorem OMA.solution : type_of% @OMA.S_mo_402420.main := by
  refine ⟨⟨fun ps hd a0 c0 hm z => split z ps hd a0 c0 hm, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨dot_nonneg, dot_zero_iff, ?_⟩⟩
  · intro ps _ a0 _ _ p _ hp
    exact sub_ne_zero.mpr (Ne.symm hp)
  · intro ω1 ω2 η1 η2 hne cs
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hs
      have e1 : η1 = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hs
        · exact h
      have e2 : η2 = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h hs
        · exact h
      apply hne; rw [e1, e2]; ring
    · intro h; simp [h]
  · intro c hc; simpa [sumInt] using hc
  · intro c; simp [sumInt]
  · intro g h
    constructor
    · intro H
      exact (dot_zero_iff g h).mp (H h)
    · intro H ω
      exact dot_of_zero g h ω H
