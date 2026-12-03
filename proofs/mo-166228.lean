import OMAStatements.S_mo_166228
import Mathlib

namespace OMA.H166228
open OMA.S_mo_166228

lemma notin (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c : ℝ)
    (h : ∀ q ∈ T \ {p}, c ≤ a * q.1 + b * q.2) (hp : a * p.1 + b * p.2 < c) :
    p ∉ convexHull ℝ (T \ {p}) := by
  intro hm
  have hl : IsLinearMap ℝ (fun q : ℝ × ℝ => a * q.1 + b * q.2) :=
    ⟨fun x y => by simp; ring, fun s x => by simp; ring⟩
  have := convexHull_min (s := T \ {p}) (t := {q : ℝ × ℝ | c ≤ a * q.1 + b * q.2}) h
    (convex_halfSpace_ge hl c) hm
  exact absurd this (not_le.mpr hp)

lemma mid (T : Set (ℝ × ℝ)) (p q r : ℝ × ℝ) (hq : q ∈ T \ {p}) (hr : r ∈ T \ {p})
    (hp : p = (1/2 : ℝ) • q + (1/2 : ℝ) • r) : p ∈ convexHull ℝ (T \ {p}) :=
  segment_subset_convexHull hq hr ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, hp.symm⟩

end OMA.H166228

open OMA.H166228 OMA.S_mo_166228 in
theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine notin _ _ 1 1 1 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> simp_all <;> norm_num
    · refine notin _ _ (-1) 1 0 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> simp_all <;> norm_num
    · refine notin _ _ (-1) (-1) (-1) ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> simp_all <;> norm_num
    · refine notin _ _ 1 (-1) 0 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> simp_all <;> norm_num
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine notin _ _ 1 1 3 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> simp_all <;> norm_num
    · refine notin _ _ (-1) 1 (-2) ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> simp_all <;> norm_num
    · refine notin _ _ (-1) (-1) (-3) ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> simp_all <;> norm_num
    · refine notin _ _ 1 (-1) 2 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> simp_all <;> norm_num
  · intro p hp hc
    apply hc.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have hs : ∀ q : ℝ × ℝ, q ∈ G₁ ∪ G₂ → q ≠ p → q ∈ (G₁ ∪ G₂) \ {p} := fun q h1 h2 => ⟨h1, h2⟩
    rcases hp with rfl | rfl | rfl | rfl
    · refine mid _ _ (0, 0) (2, 0) (hs _ (by simp [G₁]) (by simp)) (hs _ (by simp [G₂]) (by simp)) ?_
      ext <;> simp <;> norm_num
    · refine mid _ _ (0, 1) (2, 1) (hs _ (by simp [G₁]) (by simp)) (hs _ (by simp [G₂]) (by simp)) ?_
      ext <;> simp <;> norm_num
    · refine mid _ _ (1, 0) (3, 0) (hs _ (by simp [G₁]) (by simp)) (hs _ (by simp [G₂]) (by simp)) ?_
      ext <;> simp <;> norm_num
    · refine mid _ _ (1, 1) (3, 1) (hs _ (by simp [G₁]) (by simp)) (hs _ (by simp [G₂]) (by simp)) ?_
      ext <;> simp <;> norm_num
