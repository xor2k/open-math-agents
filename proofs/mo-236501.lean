import OMAStatements.S_mo_236501
import Mathlib

open OMA.S_mo_236501

lemma OMA.cyc (P : Fin 3 → Fin 3 → Prop) (f : Fin 3 → Fin 3)
    (htr : ∀ a b c, P a b → P b c → P a c) (hanti : ∀ a b, P a b → P b a → a = b)
    (hf : ∀ a b, P a b → P (f a) (f b)) (h3 : ∀ a, f (f (f a)) = a)
    (hne : ∀ a, f a ≠ a) (hne2 : ∀ a, f (f a) ≠ a) (hcases : ∀ a b, a ≠ b → b = f a ∨ b = f (f a))
    (a b : Fin 3) (hab : P a b) : a = b := by
  by_contra hne'
  rcases hcases a b hne' with rfl | rfl
  · have h1 := hf _ _ hab
    have h2 := hf _ _ h1
    rw [h3] at h2
    have h4 := htr _ _ _ hab h1
    exact hne2 a (hanti _ _ h4 h2).symm
  · have h1 := hf _ _ hab
    rw [h3] at h1
    have h2 := hf _ _ h1
    have h4 := htr _ _ _ h2 h1
    exact hne2 a (hanti _ _ hab h4).symm

lemma OMA.conj_idx (i : Index) : conjugate (reflection i) = reflection (![1, 2, 0] i) := by
  fin_cases i <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_236501.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro R hR
    obtain ⟨hrefl, htr, hanti, hconj⟩ := hR
    have hmem : ∀ i, reflection i ∈ refls := by intro i; fin_cases i <;> decide
    have key : ∀ a b, onIndices R a b → a = b := by
      refine OMA.cyc (onIndices R) ![1, 2, 0] ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide)
      · intro a b c h1 h2; exact htr _ (hmem a) _ (hmem b) _ (hmem c) h1 h2
      · intro a b h1 h2
        have := hanti _ (hmem a) _ (hmem b) h1 h2
        exact (by
          fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert this; decide))
      · intro a b h
        have := hconj _ (hmem a) _ (hmem b) h
        rw [OMA.conj_idx, OMA.conj_idx] at this
        exact this
    have hid : ∀ s : Finset Index, Ideal (onIndices R) s := by
      intro s a b hab hb
      rw [key a b hab]; exact hb
    have h8 : ∀ inst : DecidablePred (Ideal (onIndices R)),
        (@Finset.filter _ (Ideal (onIndices R)) inst Finset.univ).card = 8 := by
      intro inst
      rw [Finset.filter_true_of_mem (fun s _ => hid s)]
      simp
    unfold idealCount ideals
    exact h8 _
  · have h5 : (ideals rootLE).card = 5 := by decide +kernel
    have e : ∀ i : DecidableRel rootLE, (@ideals rootLE i).card = 5 := by
      intro i
      rw [Subsingleton.elim i instDecidableRelIndexRootLE]
      exact h5
    unfold idealCount
    exact e _
  · decide
  · intro h
    have := h.2.2.2 (reflection 0) (by decide) (reflection 2) (by decide) (by decide)
    exact absurd this (by decide)
