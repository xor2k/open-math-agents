import OMAStatements.S_mo_512584
import Mathlib

namespace P512584
open OMA.S_mo_512584 CategoryTheory

def CC : Type := Bool ⊕ ℕ

instance : Preorder CC := inferInstanceAs (Preorder (Bool ⊕ ℕ))

def fval (i : Fin 2) (x : CC) : CC :=
  match (x : Bool ⊕ ℕ) with
  | Sum.inl b => (Sum.inl b : Bool ⊕ ℕ)
  | Sum.inr n => if i = 1 then (Sum.inr (n + 1) : Bool ⊕ ℕ) else (Sum.inr n : Bool ⊕ ℕ)

lemma fval_mono {i j : Fin 2} {x y : CC} (hij : i ≤ j) (hxy : x ≤ y) : fval i x ≤ fval j y := by
  rcases x with b | n <;> rcases y with b' | n'
  · exact hxy
  · exact absurd hxy Sum.not_inl_le_inr
  · exact absurd hxy Sum.not_inr_le_inl
  · have hxy' : n ≤ n' := Sum.inr_le_inr_iff.1 hxy
    have himp : i = 1 → j = 1 := by
      intro h; subst h; exact le_antisymm (Fin.le_last j) hij
    show (if i = 1 then (Sum.inr (n + 1) : Bool ⊕ ℕ) else Sum.inr n) ≤
      (if j = 1 then (Sum.inr (n' + 1) : Bool ⊕ ℕ) else Sum.inr n')
    by_cases h1 : i = 1
    · rw [if_pos h1, if_pos (himp h1)]
      exact Sum.inr_le_inr_iff.2 (by omega)
    · rw [if_neg h1]
      by_cases h2 : j = 1
      · rw [if_pos h2]; exact Sum.inr_le_inr_iff.2 (by omega)
      · rw [if_neg h2]; exact Sum.inr_le_inr_iff.2 hxy'

def Fbi : Fin 2 × CC ⥤ CC where
  obj p := fval p.1 p.2
  map {p q} h := homOfLE (fval_mono (leOfHom h.1) (leOfHom h.2))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def bot : CC := (Sum.inl false : Bool ⊕ ℕ)

def Malg : Endofunctor.Algebra (globalEndofunctor Fbi) where
  a := (Functor.const (Fin 2)).obj bot
  str := { app := fun i => homOfLE (le_refl bot), naturality := fun _ _ _ => Subsingleton.elim _ _ }

lemma carrier_inl (G : Endofunctor.Algebra (globalEndofunctor Fbi)) (i : Fin 2) :
    ∃ b, G.a.obj i = Sum.inl b := by
  have h1 : ∃ b, G.a.obj 1 = Sum.inl b := by
    rcases hx : G.a.obj 1 with b | n
    · exact ⟨b, rfl⟩
    · exfalso
      have := leOfHom (G.str.app 1)
      change fval 1 (G.a.obj 1) ≤ G.a.obj 1 at this
      rw [hx] at this
      have h2 := Sum.inr_le_inr_iff.1 this
      omega
  obtain ⟨b, hb⟩ := h1
  have hle : G.a.obj i ≤ G.a.obj 1 := leOfHom (G.a.map (homOfLE (Fin.le_last i)))
  rw [hb] at hle
  rcases hx : G.a.obj i with b' | n
  · exact ⟨b', rfl⟩
  · rw [hx] at hle; exact absurd hle Sum.not_inr_le_inl

lemma bot_le (G : Endofunctor.Algebra (globalEndofunctor Fbi)) (i : Fin 2) : bot ≤ G.a.obj i := by
  obtain ⟨b, hb⟩ := carrier_inl G i
  rw [hb]
  exact Sum.inl_le_inl_iff.2 (Bool.false_le b)

lemma M_initial : Nonempty (Limits.IsInitial Malg) := by
  refine ⟨Limits.IsInitial.ofUniqueHom
    (fun G => ⟨⟨fun i => homOfLE (bot_le G i), fun _ _ _ => Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _⟩) (fun G m => ?_)⟩
  apply Endofunctor.Algebra.Hom.ext
  apply NatTrans.ext
  funext i
  exact Subsingleton.elim _ _

lemma not_pointwise : ¬ Nonempty (Limits.IsInitial (pointwiseAlgebra Fbi Malg 0)) := by
  rintro ⟨h⟩
  let Y : Endofunctor.Algebra (pointwiseEndofunctor Fbi 0) :=
    { a := ((Sum.inr 0 : Bool ⊕ ℕ) : CC),
      str := homOfLE (show fval 0 ((Sum.inr 0 : Bool ⊕ ℕ) : CC) ≤ ((Sum.inr 0 : Bool ⊕ ℕ) : CC) from
        le_of_eq rfl) }
  have := leOfHom (h.to Y).f
  change bot ≤ ((Sum.inr 0 : Bool ⊕ ℕ) : CC) at this
  exact Sum.not_inl_le_inr this

end P512584

open OMA.S_mo_512584 P512584 CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  have := (h (Fin 2) CC Fbi Malg).1 M_initial 0
  exact not_pointwise this
