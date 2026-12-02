import OMAStatements.S_mo_330816
import Mathlib

namespace OMAH330816
lemma mono {X Y : Type} (φ : Set Y → Set X) (hU : ∀ S T : Set Y, φ (S ∪ T) = φ S ∪ φ T)
    {S T : Set Y} (h : S ⊆ T) : φ S ⊆ φ T := by
  have : φ T = φ S ∪ φ T := by rw [← hU, Set.union_eq_right.mpr h]
  rw [this]; exact Set.subset_union_left
end OMAH330816

theorem OMA.solution : type_of% @OMA.S_mo_330816.main := by
  intro X Y _ _
  refine ⟨fun f => ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun s => Set.preimage_iUnion, fun s => Set.preimage_iInter⟩, ?_⟩
  intro φ ⟨h0, h1, hU, hI, hC, hSU, hSI⟩
  have ex : ∀ x : X, ∃ y : Y, x ∈ φ {y} := by
    intro x
    have hY : Nonempty Y := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have : (Set.univ : Set Y) = ∅ := Set.eq_empty_of_isEmpty _
      have hx : x ∈ φ Set.univ := by rw [h1]; trivial
      rw [this, h0] at hx; exact hx
    obtain ⟨g, hg⟩ := exists_surjective_nat Y
    by_contra hno
    push Not at hno
    have e : (⋂ n, ({g n}ᶜ : Set Y)) = ∅ := by
      ext y; obtain ⟨n, rfl⟩ := hg y; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨n, by simp⟩
    have hx : x ∈ φ (⋂ n, ({g n}ᶜ : Set Y)) := by
      rw [hSI]; simp only [Set.mem_iInter]; intro n; rw [hC]; exact hno _
    rw [e, h0] at hx; exact hx
  choose f hf using ex
  have key : ∀ S : Set Y, φ S = f ⁻¹' S := by
    intro S; ext x; constructor
    · intro hx; by_contra hn
      have : S ⊆ {f x}ᶜ := by intro y hy hy'; rw [Set.mem_singleton_iff] at hy'; exact hn (show f x ∈ S from hy' ▸ hy)
      have := OMAH330816.mono φ hU this hx
      rw [hC] at this; exact this (hf x)
    · intro hx
      exact OMAH330816.mono φ hU (Set.singleton_subset_iff.mpr hx) (hf x)
  refine ⟨f, key, fun g hg => funext fun x => ?_⟩
  have := hf x; rw [hg] at this; exact this
