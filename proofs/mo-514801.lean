import OMAStatements.S_mo_514801
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_514801

lemma insED (p : V) : inside e d p ↔ p.2 ≤ p.1 := by
  unfold inside e d
  constructor
  · rintro ⟨i, j, h1, h2⟩; simp at h1 h2; omega
  · intro h; exact ⟨p.1 - p.2, p.2, by simp; omega, by simp⟩

lemma insDF (p : V) : inside d f p ↔ p.1 ≤ p.2 := by
  unfold inside d f
  constructor
  · rintro ⟨i, j, h1, h2⟩; simp at h1 h2; omega
  · intro h; exact ⟨p.1, p.2 - p.1, by simp, by simp; omega⟩

lemma insEF (p : V) : inside e f p := ⟨p.1, p.2, by simp [e, f], by simp [e, f]⟩

lemma bd (F : V → V → Prop) (p : V) (h : ray F p) : (-1 : Int) + boundary F p = 0 := by
  unfold boundary
  split_ifs <;> simp_all

end OMA_Helpers

open OMA.S_mo_514801 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_514801.main := by
  refine ⟨⟨?_, ?_, ?_, bd _⟩, ⟨?_, ?_, ?_, bd _⟩, ?_, ?_, ?_⟩
  · intro p; exact ⟨e, f, ⟨rfl, rfl⟩, insEF p⟩
  · rintro a b ⟨rfl, rfl⟩; simp [e, f]
  · refine ⟨fun p => p.1 + p.2, ?_⟩
    rintro a b ⟨rfl, rfl⟩
    refine ⟨1, 1, fun p => ⟨by simp, ?_⟩⟩
    simp [insEF p]
  · intro p
    by_cases h : p.2 ≤ p.1
    · exact ⟨e, d, Or.inl ⟨rfl, rfl⟩, (insED p).2 h⟩
    · exact ⟨d, f, Or.inr ⟨rfl, rfl⟩, (insDF p).2 (by omega)⟩
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [e, f, d]
  · refine ⟨fun p => max (2 * p.1 + p.2) (p.1 + 2 * p.2), ?_⟩
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨2, 1, fun p => ⟨by simp only; omega, ?_⟩⟩
      rw [insED]; simp only; omega
    · refine ⟨1, 2, fun p => ⟨by simp only; omega, ?_⟩⟩
      rw [insDF]; simp only; omega
  · intro p h1 h2
    rw [insED] at h1; rw [insDF] at h2; omega
  · exact ⟨e, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨q, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · simp [d, f] at h2
    · simp [d, e] at h1
