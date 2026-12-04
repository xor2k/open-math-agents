import OMAStatements.S_mo_427083

open OMA.S_mo_427083

namespace Counterexample427083

inductive Point where
  | bottom
  | left
  | right
  | upperLeft
  | upperRight
  deriving DecidableEq

def rank : Point → Nat
  | .bottom => 0
  | .left | .right => 1
  | .upperLeft | .upperRight => 2

def below (x y : Point) : Prop :=
  x = y ∨ rank x < rank y

instance : PartialOrder Point where
  le := below
  le_refl x := Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    change below x y at hxy
    change below y z at hyz
    change below x z
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    exact Or.inr (Nat.lt_trans hxy hyz)
  le_antisymm := by
    intro x y hxy hyx
    change below x y at hxy
    change below y x at hyx
    rcases hxy with hxy | hxy
    · exact hxy
    rcases hyx with hyx | hyx
    · exact hyx.symm
    exact (Nat.lt_asymm hxy hyx).elim

instance (x y : Point) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (x = y ∨ rank x < rank y))

def diagram : Bool → Bool → Point
  | false, false => .upperLeft
  | true, false => .upperRight
  | _, true => .bottom

def row (x : Point) : Bool → Point
  | false => x
  | true => .bottom

lemma noMiddle (x : Point) :
    Point.left ≤ x → Point.right ≤ x →
      x ≤ Point.upperLeft → x ≤ Point.upperRight → False := by
  cases x <;> decide

end Counterexample427083

open Counterexample427083

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427083.main) := by
  intro h
  have hAll : ∃ p : Point, ∀ x : Point, x ≤ p ↔ ∀ i j, x ≤ diagram i j := by
    refine ⟨Point.bottom, fun x => ⟨?_, ?_⟩⟩
    · intro hx i j
      apply le_trans hx
      cases i <;> cases j <;> decide
    · intro hx
      exact hx false true
  obtain ⟨L, hL, _⟩ := (h Bool Bool Point diagram).mp hAll
  have hUpper : ∀ i, L ≤ diagram i := (hL L).mp le_rfl
  have hLeft : row Point.left ≤ L := (hL _).mpr (by
    intro i j
    cases i <;> cases j <;> decide)
  have hRight : row Point.right ≤ L := (hL _).mpr (by
    intro i j
    cases i <;> cases j <;> decide)
  exact noMiddle (L false) (hLeft false) (hRight false)
    (hUpper false false) (hUpper true false)
