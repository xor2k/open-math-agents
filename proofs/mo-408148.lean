import OMAStatements.S_mo_408148

namespace OMA.S_mo_408148

private lemma mat_eq_of_subsingleton {R : Type} [Subsingleton R] {A B : Mat R}
    (hr : A.rows = B.rows) (hc : A.cols = B.cols) : A = B := by
  rcases A with ⟨r₁, c₁, e₁⟩
  rcases B with ⟨r₂, c₂, e₂⟩
  dsimp at hr hc
  subst hr hc
  congr
  exact Subsingleton.elim _ _

end OMA.S_mo_408148

theorem OMA.solution : type_of% @OMA.S_mo_408148.main := by
  intro R _ _
  constructor
  · intro h
    let A : OMA.S_mo_408148.Mat R := ⟨1, 1, Matrix.of (fun _ _ => 1)⟩
    let B : OMA.S_mo_408148.Mat R := ⟨1, 1, Matrix.of (fun _ _ => 0)⟩
    let topLeft (M : OMA.S_mo_408148.Mat R) : R :=
      if h : 0 < M.rows ∧ 0 < M.cols then M.entries ⟨0, h.1⟩ ⟨0, h.2⟩ else 0
    have h00 := congrArg topLeft (h A B)
    have h10 : (1 : R) = 0 := by
      simpa [topLeft, OMA.S_mo_408148.dsum, A, B, finSumFinEquiv, Fin.addCases] using h00
    exact subsingleton_of_zero_eq_one h10.symm
  · intro _ A B
    exact OMA.S_mo_408148.mat_eq_of_subsingleton (Nat.add_comm _ _) (Nat.add_comm _ _)
