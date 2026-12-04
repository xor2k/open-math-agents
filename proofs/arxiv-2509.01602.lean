import OMAStatements.S_arxiv_2509_01602

open OMA.S_arxiv_2509_01602

namespace OMA.S_arxiv_2509_01602

lemma traceSquare {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    (a + b) ^ 2 = symTwo a b + 1 := by
  unfold symTwo
  linear_combination h

lemma traceFourth {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    (a + b) ^ 4 = symFour a b + 3 * symTwo a b + 2 := by
  unfold symFour symTwo
  linear_combination (3 * a ^ 2 + 5 * a * b + 3 * b ^ 2 + 2) * h

end OMA.S_arxiv_2509_01602

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_01602.main := by
  intro R inst a b c d e f hab hcd hef
  constructor
  · calc
      _ = (a + b) ^ 4 + (c + d) ^ 2 * (e + f) ^ 2 +
          2 * (a + b) ^ 2 * (c + d) * (e + f) := by ring
      _ = _ := by
        rw [traceFourth a b hab, traceSquare a b hab,
          traceSquare c d hcd, traceSquare e f hef]
        ring
  · calc
      _ = (a + b) ^ 4 + (c + d) ^ 4 + 2 * (a + b) ^ 2 * (c + d) ^ 2 := by ring
      _ = _ := by
        rw [traceFourth a b hab, traceFourth c d hcd, traceSquare a b hab, traceSquare c d hcd]
        ring
