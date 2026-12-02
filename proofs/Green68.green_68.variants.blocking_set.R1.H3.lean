import OMAReductions.R_Green68_green_68_variants_blocking_set_R1
import Mathlib

/-! Lines through a point of the projective plane over `ZMod p`.

A plane `W` of `V = (ZMod p)^3` containing the line `N` spanned by a point is determined by its
image in the two-dimensional quotient `V ⧸ N`, and that image is a one-dimensional subspace, that
is a point of the projective line over `ZMod p`, which has `p + 1` points. Hence at most `p + 1`
planes contain a given point, and a family of planes each meeting `E` has at most
`|E| (p + 1)` members. -/

namespace Green68Pencil

open Module

variable {p : ℕ} [hp : Fact p.Prime]

lemma pencil_card (x : Projectivization (ZMod p) (Fin 3 → ZMod p)) :
    {W : Submodule (ZMod p) (Fin 3 → ZMod p) | finrank (ZMod p) W = 2 ∧ x.submodule ≤ W}.ncard ≤ p + 1 := by
  set N := x.submodule with hN
  have hN1 : finrank (ZMod p) N = 1 := x.finrank_submodule
  have hV : finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by simp
  have hQ : finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ N) = 2 := by
    have := N.finrank_quotient_add_finrank
    omega
  let T : Set (Submodule (ZMod p) ((Fin 3 → ZMod p) ⧸ N)) := {U | finrank (ZMod p) U = 1}
  have hT : T = Set.range (Projectivization.submodule (K := ZMod p) (V := (Fin 3 → ZMod p) ⧸ N)) := by
    ext U
    constructor
    · intro hU
      exact ⟨Projectivization.mk'' U hU, Projectivization.submodule_mk'' U hU⟩
    · rintro ⟨y, rfl⟩
      exact y.finrank_submodule
  have hTcard : T.ncard = p + 1 := by
    rw [hT, Set.ncard_range_of_injective Projectivization.submodule_injective,
      Projectivization.card_of_finrank_two (ZMod p) ((Fin 3 → ZMod p) ⧸ N) hQ, Nat.card_zmod]
  rw [← hTcard]
  apply Set.ncard_le_ncard_of_injOn (fun W => W.map N.mkQ)
  · rintro W ⟨hW2, hNW⟩
    show finrank (ZMod p) (W.map N.mkQ) = 1
    have hcomap : (W.map N.mkQ).comap N.mkQ = W := by
      rw [Submodule.comap_map_mkQ]
      exact sup_eq_right.mpr hNW
    have hne_bot : W.map N.mkQ ≠ ⊥ := by
      intro h
      rw [h, Submodule.comap_bot, Submodule.ker_mkQ] at hcomap
      rw [← hcomap] at hW2
      omega
    have hne_top : W.map N.mkQ ≠ ⊤ := by
      intro h
      rw [h, Submodule.comap_top] at hcomap
      rw [← hcomap, finrank_top] at hW2
      omega
    have h1 : finrank (ZMod p) (W.map N.mkQ) ≠ 0 := by
      rwa [Ne, Submodule.finrank_eq_zero]
    have h2 : finrank (ZMod p) (W.map N.mkQ) ≤ 2 := hQ ▸ Submodule.finrank_le _
    have h3 : finrank (ZMod p) (W.map N.mkQ) ≠ 2 := by
      intro h
      exact hne_top (Submodule.eq_top_of_finrank_eq (h.trans hQ.symm))
    omega
  · rintro W₁ ⟨-, h₁⟩ W₂ ⟨-, h₂⟩ heq
    have e := congrArg (Submodule.comap N.mkQ) heq
    simp only [Submodule.comap_map_mkQ] at e
    rwa [sup_eq_right.mpr h₁, sup_eq_right.mpr h₂] at e

theorem pencils (E : Set (Projectivization (ZMod p) (Fin 3 → ZMod p)))
    (L : Set (Submodule (ZMod p) (Fin 3 → ZMod p)))
    (hL : ∀ W ∈ L, finrank (ZMod p) W = 2 ∧ ∃ x ∈ E, x.submodule ≤ W) :
    L.ncard ≤ E.ncard * (p + 1) := by
  classical
  let S : Projectivization (ZMod p) (Fin 3 → ZMod p) → Set (Submodule (ZMod p) (Fin 3 → ZMod p)) :=
    fun x => {W | finrank (ZMod p) W = 2 ∧ x.submodule ≤ W}
  have hE : E.Finite := Set.toFinite E
  have hsub : L ⊆ ⋃ x ∈ hE.toFinset, S x := by
    intro W hW
    obtain ⟨h2, x, hx, hxW⟩ := hL W hW
    exact Set.mem_biUnion (hE.mem_toFinset.mpr hx) ⟨h2, hxW⟩
  calc L.ncard ≤ (⋃ x ∈ hE.toFinset, S x).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ∑ x ∈ hE.toFinset, (S x).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _x ∈ hE.toFinset, (p + 1) := Finset.sum_le_sum fun x _ => pencil_card x
    _ = E.ncard * (p + 1) := by
      rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card E hE]

end Green68Pencil

theorem OMA.solution : OMA.R_Green68_green_68_variants_blocking_set_R1.H3 := by
  intro p _ E L hL
  exact Green68Pencil.pencils E L hL
