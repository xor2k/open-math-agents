import OMAStatements.S_mo_426463

open OMA.S_mo_426463

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  constructor
  · intro R _ h
    have triple (x y z : R) : (x * y * z) + (x * y * z) = 0 := by
      have hneg : x * y * z = -(x * y * z) := by
        calc
          x * y * z = -(z * (x * y)) := h (x * y) z
          _ = -((z * x) * y) := by rw [mul_assoc]
          _ = -((-(x * z)) * y) := by rw [h z x]
          _ = (x * z) * y := by rw [neg_mul, neg_neg]
          _ = x * (z * y) := mul_assoc x z y
          _ = x * (-(y * z)) := by rw [h z y]
          _ = -(x * y * z) := by rw [mul_neg, mul_assoc]
      calc
        (x * y * z) + (x * y * z) = (x * y * z) + -(x * y * z) :=
          congrArg (fun t : R => (x * y * z) + t) hneg
        _ = 0 := add_neg_cancel _
    refine ⟨triple, ?_⟩
    intro ht x y z l
    rw [ht _ (triple x y z)]
    induction l with
    | nil => rfl
    | cons a l ih =>
      change l.foldl (· * ·) (0 * a) = 0
      simpa only [zero_mul] using ih
  · intro R _ h
    have hneg (x : R) : x = -x := by
      simpa only [mul_one, one_mul] using h x 1
    constructor
    · calc
        (2 : R) = 1 + 1 := (one_add_one_eq_two : (1 : R) + 1 = 2).symm
        _ = 1 + -(1 : R) := congrArg (fun t : R => 1 + t) (hneg 1)
        _ = 0 := add_neg_cancel _
    · intro x y
      exact (h x y).trans (hneg (y * x)).symm
