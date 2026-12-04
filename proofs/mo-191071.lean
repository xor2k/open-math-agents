import OMAStatements.S_mo_191071

open OMA.S_mo_191071

theorem OMA.solution : type_of% @OMA.S_mo_191071.main := by
  intro h
  obtain ⟨S, hproper, hclosed, _⟩ :=
    h ℕ ℕ (fun _ => 0) (fun n _ => n) Cardinal.mk_nat
  apply hproper
  apply Set.eq_univ_of_forall
  intro n
  exact hclosed n Fin.elim0 (fun j => Fin.elim0 j)
