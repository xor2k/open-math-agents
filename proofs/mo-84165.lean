import OMAStatements.S_mo_84165

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  have h1 := h (-1) (by norm_num) (fun _ => 1) (by
    intro hz
    have := congr_fun hz 0
    norm_num at this)
  have heval : eval (fun _ : Fin 5 => (1 : ℂ)) (OMA.S_mo_84165.F (-1)) = 0 := by
    simp [OMA.S_mo_84165.F]
  obtain ⟨i, hi⟩ := h1 heval
  apply hi
  simp only [OMA.S_mo_84165.F, Fin.sum_univ_five, Fin.prod_univ_five, Fin.isValue]
  fin_cases i <;> simp [pderiv_X]
