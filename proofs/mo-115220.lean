import OMAStatements.S_mo_115220
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_115220 (Chart PolynomialIso orbit)

theorem pull {X : Type} {A B : Chart X} (u : X → X)
    (h : ∀ i, OMA.S_mo_115220.Poly A (B.coord i ∘ u)) {f : X → ℂ}
    (hf : OMA.S_mo_115220.Poly B f) : OMA.S_mo_115220.Poly A (f ∘ u) := by
  induction hf with
  | const c => exact OMA.S_mo_115220.Poly.const c
  | var i => exact h i
  | add _ _ h1 h2 => exact OMA.S_mo_115220.Poly.add h1 h2
  | mul _ _ h1 h2 => exact OMA.S_mo_115220.Poly.mul h1 h2

theorem iso_iff {X : Type} (A B : Chart X) (u : Equiv.Perm X) :
    PolynomialIso A B u ↔
      ∀ f, OMA.S_mo_115220.Poly B f ↔ OMA.S_mo_115220.Poly A (f ∘ u) := by
  constructor
  · rintro ⟨h1, h2⟩ f
    refine ⟨pull u h1, fun h => ?_⟩
    have h3 := pull u.symm h2 h
    have e : (f ∘ u) ∘ u.symm = f := by ext x; simp
    rwa [e] at h3
  · intro h
    refine ⟨fun i => (h _).1 (OMA.S_mo_115220.Poly.var i), fun j => (h _).2 ?_⟩
    have e : (A.coord j ∘ u.symm) ∘ u = A.coord j := by ext x; simp
    rw [e]
    exact OMA.S_mo_115220.Poly.var j

theorem orbit_sub {X : Type} {H : Set (Equiv.Perm X)}
    (hs : ∀ u ∈ H, u.symm ∈ H) (ht : ∀ u ∈ H, ∀ v ∈ H, u.trans v ∈ H)
    {A B : Chart X} {u : Equiv.Perm X} (hu : u ∈ H)
    (h : ∀ f, OMA.S_mo_115220.Poly B f ↔ OMA.S_mo_115220.Poly A (f ∘ u)) :
    orbit H A = orbit H B := by
  ext S
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨u.symm.trans v, ht _ (hs u hu) _ hv, ?_⟩
    ext f
    have e : (f ∘ (u.symm.trans v)) ∘ u = f ∘ v := by ext x; simp
    simp only [Set.mem_setOf_eq]
    rw [h, e]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨u.trans v, ht _ hu _ hv, ?_⟩
    ext f
    exact h (f ∘ v)

theorem orbit_iff {X : Type} {H : Set (Equiv.Perm X)} (hr : Equiv.refl X ∈ H)
    (hs : ∀ u ∈ H, u.symm ∈ H) (ht : ∀ u ∈ H, ∀ v ∈ H, u.trans v ∈ H)
    (A B : Chart X) : (∃ u ∈ H, PolynomialIso A B u) ↔ orbit H A = orbit H B := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact orbit_sub hs ht hu ((iso_iff A B u).1 h)
  · intro h
    have h1 : {f | OMA.S_mo_115220.Poly B f} ∈ orbit H B := ⟨Equiv.refl X, hr, rfl⟩
    rw [← h] at h1
    obtain ⟨u, hu, h2⟩ := h1
    exact ⟨u, hu, (iso_iff A B u).2 fun f => Set.ext_iff.1 h2 f⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_115220.main := by
  intro X
  refine ⟨OMA_Helpers.iso_iff, fun H hr hs ht => ⟨OMA_Helpers.orbit_iff hr hs ht, ?_⟩⟩
  intro C A hA
  constructor
  · intro h
    ext S
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact (OMA_Helpers.orbit_iff hr hs ht B A).1 (h B hB A hA)
    · intro hS
      exact ⟨A, hA, (Set.mem_singleton_iff.1 hS).symm⟩
  · intro h B hB D hD
    have key : ∀ E ∈ C, OMA.S_mo_115220.orbit H E = OMA.S_mo_115220.orbit H A := by
      intro E hE
      have h1 := Set.mem_image_of_mem (OMA.S_mo_115220.orbit H) hE
      rw [h] at h1
      exact h1
    exact (OMA_Helpers.orbit_iff hr hs ht B D).2 ((key B hB).trans (key D hD).symm)
