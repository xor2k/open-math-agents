import OMAStatements.S_mo_299522

open OMA.S_mo_299522

namespace OMA.S_mo_299522

def solutionEdges (a b c : Bool) (i j : Fin 3) : Bool :=
  match i.val, j.val with
  | 0, 1 => a
  | 1, 0 => a
  | 0, 2 => b
  | 2, 0 => b
  | 1, 2 => c
  | 2, 1 => c
  | _, _ => false

lemma solutionEdges_counts (a b c : Bool) :
    (∀ i, triangles (solutionEdges a b c) i = 0) ∨
    (∀ i, triangles (solutionEdges a b c) i = 1) := by
  cases a <;> cases b <;> cases c
  all_goals
    first
    | left
      intro i
      fin_cases i <;> decide
    | right
      intro i
      fin_cases i <;> decide

end OMA.S_mo_299522

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  intro E hdiag hsym
  have hE : E = solutionEdges (E 0 1) (E 0 2) (E 1 2) := by
    funext i j
    fin_cases i <;> fin_cases j <;> first
      | exact hdiag _
      | rfl
      | exact hsym _ _
  conv =>
    lhs
    intro i
    rw [hE]
  conv =>
    rhs
    intro i
    rw [hE]
  exact solutionEdges_counts (E 0 1) (E 0 2) (E 1 2)
