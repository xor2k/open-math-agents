import OMAStatements.S_mo_451760
import Mathlib

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj OMA.S_mo_451760

universe v' u' w'

namespace Aux451760

variable {V : Type u'} [Category.{v'} V] [CartesianMonoidalCategory V] (Pic : Vᵒᵖ ⥤ AddCommGrpCat.{w'})

theorem pb_comp {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) (L : Pic.obj (Opposite.op Z)) :
    pb Pic f (pb Pic g L) = pb Pic (f ≫ g) L := by
  unfold pb
  rw [op_comp, Pic.map_comp]
  rfl

theorem pb_id {X : V} (L : Pic.obj (Opposite.op X)) : pb Pic (𝟙 X) L = L := by
  unfold pb
  rw [op_id, Pic.map_id]
  rfl

variable (hpt : ∀ P : Pic.obj (Opposite.op (𝟙_ V)), P = 0)

include hpt in
theorem pb_const {X Y : V} (y : 𝟙_ V ⟶ Y) (L : Pic.obj (Opposite.op Y)) : pb Pic (toUnit X ≫ y) L = 0 := by
  rw [← pb_comp, hpt (pb Pic y L), map_zero]

variable {A : V} [GrpObj A]

theorem prim_add {L : Pic.obj (Opposite.op A)} (h : Primitive Pic A L) {B : V} (f g : B ⟶ A) :
    pb Pic (lift f g ≫ μ) L = pb Pic f L + pb Pic g L := by
  unfold Primitive at h
  rw [← pb_comp, h, map_add, pb_comp, pb_comp, lift_fst, lift_snd]

include hpt in
theorem prim_trans {L : Pic.obj (Opposite.op A)} (h : Primitive Pic A L) : TranslationInvariant Pic A L := by
  intro a
  unfold translation
  rw [prim_add Pic h, pb_id, pb_const Pic hpt, add_zero]

include hpt in
theorem fam_prim {T : V} (hc : CubeTheorem Pic A T) (t₀ t : 𝟙_ V ⟶ T) (M : Pic.obj (Opposite.op (T ⊗ A)))
    (h0 : pb Pic (fibre A t₀) M = 0) : Primitive Pic A (pb Pic (fibre A t) M) := by
  -- normalise the family along T x {0}
  let s : T ⟶ T ⊗ A := lift (𝟙 T) (toUnit T ≫ η)
  let M' := M - pb Pic (fst T A ≫ s) M
  have hfib : ∀ t : 𝟙_ V ⟶ T, pb Pic (fibre A t) M' = pb Pic (fibre A t) M := by
    intro t
    have h1 : fibre A t ≫ fst T A ≫ s = toUnit A ≫ t ≫ s := by
      unfold fibre
      rw [lift_fst_assoc, Category.assoc]
    rw [map_sub, pb_comp, h1, pb_const Pic hpt, sub_zero]
  have hsec : pb Pic s M' = 0 := by
    have h1 : s ≫ fst T A ≫ s = s := by
      rw [← Category.assoc, lift_fst, Category.id_comp]
    rw [map_sub, pb_comp, h1, sub_self]
  let N := pb Pic (T ◁ μ[A]) M' - pb Pic (T ◁ fst A A) M' - pb Pic (T ◁ snd A A) M'
  have hfw : ∀ (t : 𝟙_ V ⟶ T) (f : A ⊗ A ⟶ A), fibre (A ⊗ A) t ≫ T ◁ f = f ≫ fibre A t := by
    intro t f
    unfold fibre
    ext <;> simp
  have hface : ∀ (t : 𝟙_ V ⟶ T), pb Pic (fibre (A ⊗ A) t) N =
      pb Pic μ (pb Pic (fibre A t) M) - pb Pic (fst A A) (pb Pic (fibre A t) M)
        - pb Pic (snd A A) (pb Pic (fibre A t) M) := by
    intro t
    simp only [N, map_sub, pb_comp, hfw]
    simp only [← pb_comp]
    simp only [M', ← map_sub]
    rw [hfib t]
  have hs2 : T ◁ (toUnit A ≫ η[A]) = fst T A ≫ s := by
    ext <;> simp [s]
  have hz : pb Pic (T ◁ (toUnit A ≫ η[A])) M' = 0 := by
    rw [hs2, ← pb_comp, hsec, map_zero]
  have hN : N = 0 := by
    apply hc t₀
    · rw [hface, h0]
      simp
    · simp only [N, map_sub, pb_comp, ← whiskerLeft_comp, lift_fst, lift_snd]
      rw [hz, show lift (toUnit A ≫ η) (𝟙 A) ≫ μ[A] = 𝟙 A from lift_comp_one_left _ _]
      simp
    · simp only [N, map_sub, pb_comp, ← whiskerLeft_comp, lift_fst, lift_snd]
      rw [hz, show lift (𝟙 A) (toUnit A ≫ η) ≫ μ[A] = 𝟙 A from lift_comp_one_right _ _]
      simp
  have h1 := hface t
  rw [hN, map_zero] at h1
  unfold Primitive
  rw [sub_sub] at h1
  exact (sub_eq_zero.1 h1.symm)

theorem trans_alg {Param : V → Prop} (hA : Param A) (K : Pic.obj (Opposite.op A)) (a : 𝟙_ V ⟶ A) :
    AlgEquivZero Pic Param A (pb Pic (translation a) K - K) := by
  let sw : A ⊗ A ⟶ A ⊗ A := lift (snd A A) (fst A A)
  have h1 : ∀ a : 𝟙_ V ⟶ A, fibre A a ≫ sw ≫ μ = translation a := by
    intro a
    unfold fibre translation
    rw [← Category.assoc]
    congr 1
    ext <;> simp [sw]
  have h2 : ∀ a : 𝟙_ V ⟶ A, fibre A a ≫ snd A A = 𝟙 A := by
    intro a
    unfold fibre
    rw [lift_snd]
  refine ⟨A, hA, η, a, pb Pic (sw ≫ μ) K - pb Pic (snd A A) K, ?_, ?_⟩
  · rw [map_sub, pb_comp, pb_comp, h1, h2]
    have : translation (η : 𝟙_ V ⟶ A) = 𝟙 A := lift_comp_one_right _ _
    rw [this, sub_self]
  · rw [map_sub, pb_comp, pb_comp, h1, h2, pb_id]

end Aux451760

open Aux451760 in
theorem OMA.solution : type_of% @OMA.S_mo_451760.main := by
  intro V _ _ Pic Param A _ hpt hcube
  refine ⟨?_, ?_⟩
  · intro T hT t₀ t M h0
    have h1 := fam_prim Pic hpt (hcube T hT) t₀ t M h0
    exact ⟨h1, prim_trans Pic hpt h1, fun B f g => prim_add Pic h1 f g⟩
  · intro hA K hK L
    have e1 : AlgEquivZero Pic Param A L → Primitive Pic A L := by
      rintro ⟨T, hT, t₀, t₁, M, h0, rfl⟩
      exact fam_prim Pic hpt (hcube T hT) t₀ t₁ M h0
    have e2 : TranslationInvariant Pic A L → AlgEquivZero Pic Param A L := by
      intro h
      obtain ⟨a, rfl⟩ := hK L h
      exact trans_alg Pic hA K a
    exact ⟨⟨fun h => prim_trans Pic hpt (e1 h), e2⟩, ⟨fun h => e1 (e2 h), prim_trans Pic hpt⟩⟩
