import OMAStatements.S_mo_291809
import Mathlib

open OMA.S_mo_291809 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291809.main) := by
  intro h
  let U : Unit → ℕ → Set Unit := fun _ _ => Set.univ
  have hU : localBase U := by
    refine ⟨fun x n => ⟨isOpen_univ, trivial, by simp [U]⟩, fun x O hO hx => ⟨0, ?_⟩⟩
    intro y _
    have : y = x := Subsingleton.elim _ _
    subst this; exact hx
  have h1 := (h Unit U hU 1).1 (by
    intro F hF _
    rw [Cardinal.mk_le_one_iff_set_subsingleton]
    intro a ha b hb
    rw [(hF a ha).2.eq_univ, (hF b hb).2.eq_univ])
  let A := basic U 0 ((), [0])
  let B := basic U 0 ((), [1])
  have hA : ∀ q ∈ A, q.2.head? = some 0 := by
    rintro q (rfl | ⟨x, t, -, -, -, rfl⟩) <;> simp
  have hB : ∀ q ∈ B, q.2.head? = some 1 := by
    rintro q (rfl | ⟨x, t, -, -, -, rfl⟩) <;> simp
  have mA : ((), [0]) ∈ A := Or.inl rfl
  have mB : ((), [1]) ∈ B := Or.inl rfl
  have hAB : A ≠ B := by
    intro e; have := hB _ (e ▸ mA); simp at this
  have := @h1 {A, B} (by
    intro s hs
    rcases hs with rfl | rfl
    · exact ⟨TopologicalSpace.GenerateOpen.basic _ ⟨0, _, rfl⟩, _, mA⟩
    · exact ⟨TopologicalSpace.GenerateOpen.basic _ ⟨0, _, rfl⟩, _, mB⟩) (by
    rw [Set.pairwise_pair]
    intro _
    have hd : Disjoint A B := by
      rw [Set.disjoint_left]
      intro q h1 h2
      have := hA q h1; rw [hB q h2] at this; simp at this
    exact ⟨hd, hd.symm⟩)
  rw [Cardinal.mk_le_one_iff_set_subsingleton] at this
  exact hAB (this (by simp) (by simp))
