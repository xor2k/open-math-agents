import OMAStatements.S_arxiv_2007_08869
import Mathlib

open MvPolynomial OMA.S_arxiv_2007_08869

namespace OMAh

theorem h_edge {V : Type*} (K : Type*) [Field K] (G : SimpleGraph V) (U : Set V) :
    edgeIdeal K G U = Ideal.span ((fun s => monomial s (1 : K)) ''
      {s | ∃ i j, (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∧ s = Finsupp.single i 1 + Finsupp.single j 1}) := by
  unfold edgeIdeal
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, by simp [X, monomial_mul]⟩
  · rintro ⟨s, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨i, j, h, by simp [X, monomial_mul]⟩

theorem h_le2 {V : Type*} {i j : V} (hne : i ≠ j) (f : V →₀ ℕ) :
    Finsupp.single i 1 + Finsupp.single j 1 ≤ f ↔ 1 ≤ f i ∧ 1 ≤ f j := by
  classical
  constructor
  · intro h
    have h1 := h i
    have h2 := h j
    simp [Finsupp.single_apply, hne, hne.symm] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hki : i = k
    · subst hki; simp [hne, hne.symm]; omega
    · by_cases hkj : j = k
      · subst hkj; simp [hne, hne.symm]; omega
      · simp [hki, hkj]

theorem h_key {V : Type*} (G : SimpleGraph V) (x : V) (d : V →₀ ℕ) :
    (∃ s, (∃ i j, (G.Adj i j ∧ i ∈ (Set.univ : Set V) ∧ j ∈ Set.univ) ∧
        s = Finsupp.single i 1 + Finsupp.single j 1) ∧ s ≤ d + Finsupp.single x 1) ↔
    ((∃ s, (∃ i j, (G.Adj i j ∧ i ∈ (insert x (G.neighborSet x))ᶜ ∧
        j ∈ (insert x (G.neighborSet x))ᶜ) ∧ s = Finsupp.single i 1 + Finsupp.single j 1) ∧ s ≤ d)
      ∨ ∃ y ∈ G.neighborSet x, Finsupp.single y 1 ≤ d) := by
  classical
  constructor
  · rintro ⟨s, ⟨i, j, ⟨hij, -, -⟩, rfl⟩, hle⟩
    have hne : i ≠ j := hij.ne
    rw [h_le2 hne] at hle
    obtain ⟨hi, hj⟩ := hle
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hi hj
    by_cases hix : i = x
    · subst hix
      right
      refine ⟨j, hij, ?_⟩
      rw [Finsupp.single_le_iff]
      simpa [hne, hne.symm] using hj
    by_cases hjx : j = x
    · subst hjx
      right
      refine ⟨i, hij.symm, ?_⟩
      rw [Finsupp.single_le_iff]
      simpa [hne, hne.symm] using hi
    have hi' : 1 ≤ d i := by
      simp [Ne.symm hix] at hi
      omega
    have hj' : 1 ≤ d j := by
      simp [Ne.symm hjx] at hj
      omega
    by_cases hin : i ∈ G.neighborSet x
    · right
      exact ⟨i, hin, Finsupp.single_le_iff.2 hi'⟩
    by_cases hjn : j ∈ G.neighborSet x
    · right
      exact ⟨j, hjn, Finsupp.single_le_iff.2 hj'⟩
    left
    refine ⟨_, ⟨i, j, ⟨hij, ?_, ?_⟩, rfl⟩, ?_⟩
    · simp [hix, hin]
    · simp [hjx, hjn]
    · rw [h_le2 hne]; exact ⟨hi', hj'⟩
  · rintro (⟨s, ⟨i, j, ⟨hij, -, -⟩, rfl⟩, hle⟩ | ⟨y, hy, hle⟩)
    · exact ⟨_, ⟨i, j, ⟨hij, trivial, trivial⟩, rfl⟩, hle.trans le_self_add⟩
    · refine ⟨_, ⟨y, x, ⟨hy.symm, trivial, trivial⟩, rfl⟩, ?_⟩
      rw [h_le2 hy.symm.ne]
      rw [Finsupp.single_le_iff] at hle
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      constructor
      · omega
      · simp


end OMAh

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := by
  intro V K _ G x b
  have hX : (X '' G.neighborSet x : Set (MvPolynomial V K)) =
      (fun s => monomial s (1 : K)) '' ((fun y => Finsupp.single y 1) '' G.neighborSet x) := by
    rw [Set.image_image]; rfl
  rw [OMAh.h_edge, OMAh.h_edge, hX, ← Ideal.span_union, ← Set.image_union,
    mem_ideal_span_monomial_image, mem_ideal_span_monomial_image]
  rw [support_mul_X]
  constructor
  · intro h d hd
    have := h (d + Finsupp.single x 1) (Finset.mem_map.2 ⟨d, hd, rfl⟩)
    obtain ⟨s, hs, hle⟩ := this
    have key := (OMAh.h_key G x d).1 ⟨s, hs, hle⟩
    rcases key with ⟨s', hs', h'⟩ | ⟨y, hy, h'⟩
    · exact ⟨s', Or.inl hs', h'⟩
    · exact ⟨_, Or.inr ⟨y, hy, rfl⟩, h'⟩
  · intro h xi hxi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.1 hxi
    obtain ⟨s, hs, hle⟩ := h d hd
    refine (OMAh.h_key G x d).2 ?_
    rcases hs with hs | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨s, hs, hle⟩
    · exact Or.inr ⟨y, hy, hle⟩

