import OMAStatements.S_mo_291249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291249.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ s t q z l m
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
    · intro h; grind
    · intro h; simp only [Prod.mk.injEq]; grind
  · intro K _ s t x y hst
    constructor
    · intro h
      rcases hst with hs | ht
      · refine ⟨x / s, ⟨by grind, ?_⟩, ?_⟩
        · grind
        · rintro r ⟨h1, _⟩; grind
      · refine ⟨y / t, ⟨?_, by grind⟩, ?_⟩
        · grind
        · rintro r ⟨_, h2⟩; grind
    · rintro ⟨q, ⟨h1, h2⟩, _⟩
      grind
  · rintro ⟨n, k, e, f, hn, he, hf, h1, h2⟩
    simp [OMA.S_mo_291249.deg] at h1 h2
    have hk : 0 < k := by
      rcases lt_trichotomy k 0 with h | h | h
      · nlinarith
      · subst h; simp at h2; omega
      · exact h
    nlinarith
  · intro a b
    refine ⟨a - b, b, by simp, ?_⟩
    intro i j h
    simp only [Prod.mk.injEq] at h ⊢
    omega
