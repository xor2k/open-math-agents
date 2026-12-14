import OMAStatements.S_mo_285803

open OMA.S_mo_285803

namespace HopfExample

private def squareZero : DGAlg Int where
  even := (baseEndOperad Int).carrier 1
  odd := (baseEndOperad Int).carrier 1
  one := (1 : Int)
  mulEE := Int.mul
  mulEO := Int.mul
  mulOE := Int.mul
  mulOO := fun _ _ => (0 : Int)
  dE := fun _ => (0 : Int)
  dO := fun _ => (0 : Int)
  mulEE_assoc := Int.mul_assoc
  mulEO_assoc := Int.mul_assoc
  mulOE_assoc := Int.mul_assoc
  mulOO_assoc_L := by intros; rfl
  mulOO_assoc_R := by intros; exact (Int.zero_mul _).trans (Int.mul_zero _).symm
  one_mulE := Int.one_mul
  one_mulO := Int.one_mul
  mulE_one := Int.mul_one
  mulO_one := Int.mul_one
  dE_lin := ⟨fun _ _ => rfl, fun r _ => (Int.mul_zero r).symm⟩
  dO_lin := ⟨fun _ _ => rfl, fun r _ => (Int.mul_zero r).symm⟩
  d_sq_E := fun _ => rfl
  d_sq_O := fun _ => rfl
  mulEE_add_L := Int.add_mul
  mulEE_add_R := Int.mul_add
  mulOO_add_L := by intros; rfl
  mulOO_add_R := by intros; rfl
  mulEO_add_L := Int.add_mul
  mulEO_add_R := Int.mul_add
  mulOE_add_L := Int.add_mul
  mulOE_add_R := Int.mul_add
  d_leibniz_EE := by
    intro a b
    change Int at a b
    change (0 : Int) = 0 * b + a * 0
    rw [Int.zero_mul, Int.mul_zero, Int.add_zero]
  d_leibniz_EO := by
    intro a b
    change Int at a b
    change (0 : Int) = 0 + a * 0
    rw [Int.mul_zero, Int.add_zero]
  d_leibniz_OE := by
    intro a b
    change Int at a b
    change (0 : Int) = 0 * b + -0
    rw [Int.zero_mul]
    rfl
  d_leibniz_OO := by
    intro a b
    change Int at a b
    change (0 : Int) = 0 * b + -(a * 0)
    rw [Int.zero_mul, Int.mul_zero]
    rfl

end HopfExample

theorem OMA.solution : type_of% @OMA.S_mo_285803.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ O h
    exact ⟨O.counit_lin, O.counit_id, fun μ ν => h μ ν⟩
  · intro R _ O E F α β ha hb n μ f g hf sf hg sg
    constructor
    · apply O.delta_counit_right μ (fun x => f (α x))
      · intro x y
        exact (congrArg f ((ha.1 n).1 x y)).trans (hf _ _)
      · intro r x
        exact (congrArg f ((ha.1 n).2 r x)).trans (sf _ _)
    · apply O.delta_counit_left μ (fun x => g (β x))
      · intro x y
        exact (congrArg g ((hb.1 n).1 x y)).trans (hg _ _)
      · intro r x
        exact (congrArg g ((hb.1 n).2 r x)).trans (sg _ _)
  · intro ε hadd hmul h
    let x : Mat2 := ⟨0, 1, 0, 0⟩
    let y : Mat2 := ⟨0, 0, 1, 0⟩
    change ε (mat2Add (mat2Mul x y) (mat2Mul y x)) = 1 at h
    rw [hadd, hmul, hmul, Int.mul_comm (ε y)] at h
    omega
  · intro R _ A x y hx hy hxy
    unfold IsMC at *
    rw [A.dO_lin.1, A.mulOO_add_L, A.mulOO_add_R, A.mulOO_add_R,
      A.even.add_assoc (A.mulOO x x), ← A.even.add_assoc (A.mulOO x y),
      hxy, A.even.zero_add, A.even.add_assoc,
      ← A.even.add_assoc (A.dO y), A.even.add_comm (A.dO y),
      A.even.add_assoc (A.mulOO x x), hy, A.even.add_zero, hx]
  · refine ⟨HopfExample.squareZero, (1 : Int), (1 : Int), ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · change (1 : Int) ≠ 0; decide
    · change (1 : Int) ≠ 0; decide
    · change (1 : Int) + 1 ≠ 0; decide
