import OMAStatements.S_arxiv_2607_22196
import Mathlib

open scoped Function

section Helpers

open Classical in
private lemma exists_not_subset {X : Type} (F : ℕ ↪ Finset X) (U : Finset X) :
    ∃ k : ℕ, (F k \ U).Nonempty := by
  by_contra h
  push Not at h
  have hsub : Finset.image F (Finset.range (U.powerset.card + 1)) ⊆ U.powerset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩
    rw [Finset.mem_powerset]
    intro x hx
    by_contra hxU
    have hne : (F k \ U).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxU⟩⟩
    exact (Finset.not_nonempty_iff_eq_empty.mpr (h k)) hne
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ F.injective, Finset.card_range] at hcard
  omega

open Classical in
private noncomputable def nextBlock {X : Type} (F : ℕ ↪ Finset X) (U : Finset X) : Finset X :=
  F (Classical.choose (exists_not_subset F U)) \ U

private lemma nextBlock_nonempty {X : Type} (F : ℕ ↪ Finset X) (U : Finset X) :
    (nextBlock F U).Nonempty := by
  classical
  exact Classical.choose_spec (exists_not_subset F U)

private lemma disjoint_nextBlock {X : Type} (F : ℕ ↪ Finset X) (U : Finset X) :
    Disjoint U (nextBlock F U) := by
  classical
  exact disjoint_sdiff_self_right

private noncomputable def accum {X : Type} (F : ℕ ↪ Finset X) : ℕ → Finset X
  | 0 => ∅
  | n + 1 => by
    classical
    exact accum F n ∪ nextBlock F (accum F n)

private lemma accum_mono {X : Type} (F : ℕ ↪ Finset X) {m n : ℕ} (h : m ≤ n) :
    accum F m ⊆ accum F n := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih =>
    intro x hx
    classical
    exact Finset.mem_union_left _ (ih hx)

private lemma nextBlock_subset_accum_succ {X : Type} (F : ℕ ↪ Finset X) (n : ℕ) :
    nextBlock F (accum F n) ⊆ accum F (n + 1) := by
  intro x hx
  classical
  exact Finset.mem_union_right _ hx

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  refine ⟨fun n => nextBlock F (accum F n), fun n => nextBlock_nonempty F (accum F n), ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hsub : nextBlock F (accum F i) ⊆ accum F j :=
      (nextBlock_subset_accum_succ F i).trans (accum_mono F hlt)
    exact (disjoint_nextBlock F (accum F j)).mono_left hsub
  · have hsub : nextBlock F (accum F j) ⊆ accum F i :=
      (nextBlock_subset_accum_succ F j).trans (accum_mono F hlt)
    exact (disjoint_nextBlock F (accum F i)).symm.mono_right hsub
