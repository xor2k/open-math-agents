import OMAStatements.S_mo_413988
import Mathlib

namespace OMA_Helpers

lemma span_map (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (ι : Type) (ω : ι → KaehlerDifferential R A)
    (h : Submodule.span A (Set.range ω) = ⊤) (N : Submodule B (KaehlerDifferential R B))
    (hN : ∀ i, KaehlerDifferential.map R R A B (ω i) ∈ N) (x : KaehlerDifferential R A) :
    KaehlerDifferential.map R R A B x ∈ N := by
  have hx : x ∈ Submodule.span A (Set.range ω) := h ▸ Submodule.mem_top
  have hle : Submodule.span A (Set.range ω) ≤
      (N.restrictScalars A).comap (KaehlerDifferential.map R R A B) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hN i
  exact hle hx

lemma top_of_D (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    (N : Submodule B (KaehlerDifferential R B))
    (hN : ∀ b, KaehlerDifferential.D R B b ∈ N) : N = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  exact hN b

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_413988.main := by
  refine ⟨?_, ?_⟩
  · intro R A B _ _ _ _ _ _ _ ι ω h
    have hA : ∀ x, KaehlerDifferential.map R R A B x ∈ Submodule.span B
        (Set.range fun i => KaehlerDifferential.map R R A B (ω i)) :=
      OMA_Helpers.span_map R A B ι ω h _ (fun i => Submodule.subset_span ⟨i, rfl⟩)
    have key : Submodule.span B (Set.range fun i => KaehlerDifferential.map R R A B (ω i)) =
        LinearMap.ker (KaehlerDifferential.map R A B B) := by
      rw [← KaehlerDifferential.range_mapBaseChange]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨TensorProduct.tmul A 1 (ω i), by simp⟩
      · rintro _ ⟨x, rfl⟩
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add]; exact add_mem hx hy
        | tmul b x =>
          rw [KaehlerDifferential.mapBaseChange_tmul]
          exact Submodule.smul_mem _ _ (hA x)
    rw [key, LinearMap.ker_eq_top, Algebra.formallyUnramified_iff]
    have hs := KaehlerDifferential.map_surjective R A B
    constructor
    · intro h0
      refine ⟨fun x y => ?_⟩
      obtain ⟨x, rfl⟩ := hs x
      obtain ⟨y, rfl⟩ := hs y
      simp [h0]
    · intro _
      exact LinearMap.ext fun x => Subsingleton.elim _ _
  · intro R A B C _ _ _ _ _ _ _ _ _ _ _ hp ι κ ω η hω hη
    apply OMA_Helpers.top_of_D
    intro c
    have hA : ∀ x, KaehlerDifferential.map R R A C x ∈ Submodule.span C
        (Set.range (fun i => KaehlerDifferential.map R R A C (ω i)) ∪
          Set.range (fun j => KaehlerDifferential.map R R B C (η j))) :=
      OMA_Helpers.span_map R A C ι ω hω _
        (fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    have hB : ∀ x, KaehlerDifferential.map R R B C x ∈ Submodule.span C
        (Set.range (fun i => KaehlerDifferential.map R R A C (ω i)) ∪
          Set.range (fun j => KaehlerDifferential.map R R B C (η j))) :=
      OMA_Helpers.span_map R B C κ η hη _
        (fun i => Submodule.subset_span (Or.inr ⟨i, rfl⟩))
    have hp' : Algebra.IsPushout R B A C := hp.symm
    induction c using hp'.out.inductionOn with
    | zero => simp
    | tmul a =>
      have := hA (KaehlerDifferential.D R A a)
      rw [KaehlerDifferential.map_D] at this
      exact this
    | smul b c hc =>
      rw [Algebra.smul_def, Derivation.leibniz]
      have := hB (KaehlerDifferential.D R B b)
      rw [KaehlerDifferential.map_D] at this
      exact add_mem (Submodule.smul_mem _ _ hc) (Submodule.smul_mem _ _ this)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
