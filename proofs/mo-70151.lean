import OMAStatements.S_mo_70151
import Mathlib

namespace OMA.S_mo_70151.Proof
open OMA.S_mo_70151

variable {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]

lemma right_superLie (C : SuperCirc V₀ V₁) (h : IsRightPreLie C) :
    IsSuperLie (commBracket C) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [IsSuperLie, commBracket, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
    AddMonoidHom.flip_apply, map_add, map_sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; abel
  · intro a b; abel
  · intro a b; abel
  · intro a b c
    linear_combination (norm := module) -(h1 a b c) - h1 b c a - h1 c a b
  · intro a b c
    linear_combination (norm := module) -(h2 a b c) - h2 b a c - h4 c a b
  · intro a b c
    linear_combination (norm := module) -(h3 a b c) + h5 b a c - h5 c a b
  · intro a b c
    linear_combination (norm := module) -(h6 a b c) - h6 b c a - h6 c a b

lemma right_oppLeft (C : SuperCirc V₀ V₁) (h : IsRightPreLie C) :
    IsLeftPreLie (oppCirc C) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [IsLeftPreLie, oppCirc, AddMonoidHom.flip_apply, map_neg, AddMonoidHom.neg_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    linear_combination (norm := module) h1 c b a
  · intro a b c
    linear_combination (norm := module) h4 c b a
  · intro a b c
    first
    | linear_combination (norm := module) h2 c a b
    | linear_combination (norm := module) -(h2 c a b)
  · intro a b c
    linear_combination (norm := module) h5 c a b
  · intro a b c
    first
    | linear_combination (norm := module) h3 c b a
    | linear_combination (norm := module) -(h3 c b a)
  · intro a b c
    first
    | linear_combination (norm := module) h6 c b a
    | linear_combination (norm := module) -(h6 c b a)

lemma left_oppRight (C : SuperCirc V₀ V₁) (h : IsLeftPreLie C) :
    IsRightPreLie (oppCirc C) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [IsRightPreLie, oppCirc, AddMonoidHom.flip_apply, map_neg, AddMonoidHom.neg_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    first
    | linear_combination (norm := module) h1 c b a
    | linear_combination (norm := module) -(h1 c b a)
  · intro a b c
    first
    | linear_combination (norm := module) h3 b c a
    | linear_combination (norm := module) -(h3 b c a)
  · intro a b c
    first
    | linear_combination (norm := module) h5 c b a
    | linear_combination (norm := module) -(h5 c b a)
  · intro a b c
    first
    | linear_combination (norm := module) h2 c b a
    | linear_combination (norm := module) -(h2 c b a)
  · intro a b c
    first
    | linear_combination (norm := module) h4 b c a
    | linear_combination (norm := module) -(h4 b c a)
  · intro a b c
    first
    | linear_combination (norm := module) h6 c b a
    | linear_combination (norm := module) -(h6 c b a)

lemma comm_opp (C : SuperCirc V₀ V₁) : commBracket (oppCirc C) = commBracket C := by
  cases C
  simp only [oppCirc, commBracket, SuperCirc.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> abel

lemma deriv_of_superLie (B : SuperCirc V₀ V₁) (hB : IsSuperLie B) (m : V₀) :
    IsDgLieDerivation B m := by
  obtain ⟨s00, s01, s11, j1, j2, j3, j4⟩ := hB
  have s10 : ∀ (a : V₁) (b : V₀), B.c10 a b = -B.c01 b a := fun a b => by rw [s01]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    have J := j1 m a b
    rw [s00 b m, s01 b (B.c00 m a)] at J
    linear_combination (norm := module) J
  · intro a b
    have J := j2 m a b
    rw [s10 b m, s11 b (B.c00 m a)] at J
    simp only [map_neg] at J
    linear_combination (norm := module) J
  · intro a b
    have J := j2 m b a
    rw [s01 b a, s10 a m] at J
    simp only [map_neg] at J
    rw [s00 b (B.c01 m a)] at J
    linear_combination (norm := module) -J
  · intro a b
    have J := j3 m a b
    rw [s10 b m, s10 b (B.c01 m a)] at J
    simp only [map_neg] at J
    linear_combination (norm := module) J

lemma left_superLie (C : SuperCirc V₀ V₁) (h : IsLeftPreLie C) :
    IsSuperLie (commBracket C) := by
  have := right_superLie _ (left_oppRight C h)
  rwa [comm_opp] at this

end OMA.S_mo_70151.Proof

open OMA.S_mo_70151 OMA.S_mo_70151.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_70151.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V₀ V₁ _ _ C
    refine ⟨fun h => ⟨right_superLie C h, right_oppLeft C h, comm_opp C, fun m => ?_⟩,
      fun h => ⟨left_superLie C h, left_oppRight C h, comm_opp C⟩⟩
    have hD := deriv_of_superLie _ (right_superLie C h) m
    refine ⟨hD, fun hm => ⟨fun a => ?_, fun a => ?_⟩⟩
    · have h0 : (commBracket C).c00 m m = 0 := by
        simp [commBracket, hm]
      have e := hD.1 m a
      rw [h0] at e
      simp only [map_zero, AddMonoidHom.zero_apply, zero_sub] at e
      linear_combination (norm := module) e
    · have h0 : (commBracket C).c00 m m = 0 := by
        simp [commBracket, hm]
      have e := hD.2.1 m a
      rw [h0] at e
      simp only [map_zero, AddMonoidHom.zero_apply, zero_sub] at e
      linear_combination (norm := module) e
  · intro R _
    have hL : IsLeftPreLie (circPoly R) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [circPoly, Polynomial.derivative_mul] <;> (try ring)
    have hR : IsRightPreLie (circExt R) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [circExt, Polynomial.derivative_mul] <;> (try ring)
    refine ⟨?_, ?_, ?_, ?_, hL, left_superLie _ hL, ?_, hR, right_superLie _ hR, ?_⟩
    · intro a b c
      simp only [cupProd, Prod.mk.injEq]
      constructor <;> ring
    · intro a
      simp [cupProd]
    · intro a₀ b₀ b₁
      simp only [cupProd, Prod.mk.injEq]
      constructor <;> ring
    · intro a b
      simp [cupProd]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [commBracket, circPoly, Polynomial.derivative_mul] <;> (try ring)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
        simp [commBracket, circExt, Polynomial.derivative_mul] <;> (try ring)
  · intro R _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a; simp [koszulPhi]
    · simp [koszulPhi]
    · intro a b
      simp only [koszulPhi, cupProd, Prod.mk.injEq, true_and]
      ring
    · intro a b
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [commBracket, circPoly, circExt] <;> (try ring)
    · intro a b
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [oppCirc, circPoly, circExt] <;> (try ring)
  · intro R _ _ α β hα _ h
    have e := h 1 Polynomial.X
    simp [circExt, circPoly] at e
    exact hα (Polynomial.C_eq_zero.mp e.symm)
