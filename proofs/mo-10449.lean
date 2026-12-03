import OMAStatements.S_mo_10449

open OMA.S_mo_10449

theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  intro A B _ _ _ _ _ _
  classical
  letI : Finite B := Module.finite_of_finite A
  letI : Fintype B := Fintype.ofFinite B
  let factors : B → Polynomial B := fun a => Polynomial.X - Polynomial.C a
  let q : Polynomial B := Finset.univ.prod factors
  have hq : q.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ factors
      (fun a _ => Polynomial.monic_X_sub_C a)
  have heval (b : B) : q.eval b = 0 := by
    change (Finset.univ.prod factors).eval b = 0
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    simp [factors]
  have hdegree : (1 : Polynomial B).degree < q.degree := by
    rw [Polynomial.degree_one]
    apply lt_of_not_ge
    intro h
    have hq_one : q = 1 := (hq.degree_le_zero_iff_eq_one).mp h
    have hz := heval (0 : B)
    rw [hq_one, Polynomial.eval_one] at hz
    exact one_ne_zero hz
  refine ⟨q + 1, hq.add_of_left hdegree, ?_⟩
  intro b
  rw [Polynomial.eval_add, heval b, Polynomial.eval_one, zero_add]
  exact one_ne_zero
