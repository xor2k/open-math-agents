import OMAStatements.S_mo_116367

open OMA.S_mo_116367

namespace OMA.P116367

open CategoryTheory

variable {C : Type 1} [Groupoid.{1} C]

theorem dich {X : C} (S : Sieve X) : S = ⊤ ∨ S = ⊥ := by
  by_cases h : ∃ (Y : C) (f : Y ⟶ X), S f
  · obtain ⟨Y, f, hf⟩ := h
    left
    rw [← Sieve.id_mem_iff_eq_top]
    have := S.downward_closed hf (Groupoid.inv f)
    rwa [Groupoid.inv_comp] at this
  · right
    ext Y f
    constructor
    · intro hf
      exact absurd ⟨Y, f, hf⟩ h
    · intro hf
      exact False.elim hf

theorem pull_bot {X Y : C} (f : Y ⟶ X) : (⊥ : Sieve X).pullback f = ⊥ := by
  ext Z g
  constructor
  · intro h
    exact False.elim h
  · intro h
    exact False.elim h

theorem p1 (J : GrothendieckTopology C) (X : C) (S : Sieve X) : S ∈ J X ↔ S = ⊤ ∨ (S = ⊥ ∧ ⊥ ∈ J X) := by
  constructor
  · intro h
    rcases dich S with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h1 ▸ h⟩
  · rintro (rfl | ⟨rfl, h⟩)
    · exact J.top_mem X
    · exact h

theorem p2 (J : GrothendieckTopology C) (X Y : C) (h : Nonempty (X ⟶ Y)) (hX : ⊥ ∈ J X) : ⊥ ∈ J Y := by
  obtain ⟨f⟩ := h
  have := J.pullback_stable (Groupoid.inv f) hX
  rwa [pull_bot] at this

def top (Z : Set C) (hZ : ∀ X Y : C, Nonempty (X ⟶ Y) → X ∈ Z → Y ∈ Z) : GrothendieckTopology C where
  sieves X := {S | S = ⊤ ∨ (S = ⊥ ∧ X ∈ Z)}
  top_mem' X := Or.inl rfl
  pullback_stable' := by
    rintro X Y S f (rfl | ⟨rfl, h⟩)
    · exact Or.inl Sieve.pullback_top
    · exact Or.inr ⟨pull_bot f, hZ X Y ⟨Groupoid.inv f⟩ h⟩
  transitive' := by
    rintro X S (rfl | ⟨rfl, h⟩) R hR
    · have := hR (Y := X) (f := 𝟙 X) trivial
      rwa [Sieve.pullback_id] at this
    · rcases dich R with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩

theorem mem_top (Z : Set C) (hZ : ∀ X Y : C, Nonempty (X ⟶ Y) → X ∈ Z → Y ∈ Z) (X : C) (S : Sieve X) :
    S ∈ (top Z hZ) X ↔ S = ⊤ ∨ (S = ⊥ ∧ X ∈ Z) := Iff.rfl

theorem bot_ne_top (X : C) : (⊥ : Sieve X) ≠ ⊤ := by
  intro h
  have h1 : (⊤ : Sieve X) (𝟙 X) := trivial
  rw [← h] at h1
  exact h1

theorem p3 (Z : Set C) (hZ : ∀ X Y : C, Nonempty (X ⟶ Y) → X ∈ Z → Y ∈ Z) :
    ∃! J : GrothendieckTopology C, ∀ X : C, ⊥ ∈ J X ↔ X ∈ Z := by
  refine ⟨top Z hZ, ?_, ?_⟩
  · intro X
    rw [mem_top]
    constructor
    · rintro (h | h)
      · exact absurd h (bot_ne_top X)
      · exact h.2
    · intro h
      exact Or.inr ⟨rfl, h⟩
  · intro J hJ
    apply GrothendieckTopology.ext
    funext X
    ext S
    rw [p1 J X S, mem_top, hJ]

theorem p4 (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type 1) :
    Presieve.IsSheaf J P ↔ ∀ X : C, ⊥ ∈ J X → ∃! _s : P.obj (Opposite.op X), True := by
  constructor
  · intro h X hX
    obtain ⟨t, -, ht⟩ := h ⊥ hX (fun _ _ hf => False.elim hf) (fun _ _ _ _ _ _ _ hf => False.elim hf)
    exact ⟨t, trivial, fun s _ => ht s (fun _ _ hf => False.elim hf)⟩
  · intro h X S hS
    rcases (p1 J X S).1 hS with rfl | ⟨rfl, hX⟩
    · exact Presieve.isSheafFor_top_sieve P
    · obtain ⟨t, -, ht⟩ := h X hX
      intro x _
      exact ⟨t, fun _ _ hf => False.elim hf, fun s _ => ht s trivial⟩

end OMA.P116367

theorem OMA.solution : type_of% @OMA.S_mo_116367.main := by
  intro C _
  refine ⟨OMA.P116367.p1, ⟨OMA.P116367.p2, OMA.P116367.p3⟩, OMA.P116367.p4, ?_⟩
  intro J hJ
  refine ⟨fun X S hS => ?_, fun P => (OMA.P116367.p4 J P).2 fun X hX => absurd hX (hJ X)⟩
  rcases (OMA.P116367.p1 J X S).1 hS with h | h
  · exact h
  · exact absurd h.2 (hJ X)
