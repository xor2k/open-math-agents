import OMAStatements.S_mo_498843

open OMA.S_mo_498843

-- Evaluating at one counts the connected graphs and then subtracts one.
private theorem distribution_eval_one (n : ℕ) :
    (distributionPolynomial n).eval 1 = ((connectedGraphs n).card : ℤ) - 1 := by
  classical
  simp [distributionPolynomial, Polynomial.eval_finsetSum]

-- Each nonempty family contributes a positive power of X - 1.
private theorem overlap_eval_one (n : ℕ) : (overlapPolynomial n).eval 1 = 0 := by
  classical
  rw [overlapPolynomial, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun F hF => ?_
  have hcard : F.card ≠ 0 := fun h =>
    (Finset.mem_erase.mp hF).1 (Finset.card_eq_zero.mp h)
  simp [hcard]

private theorem one_lt_connected_card : 1 < (connectedGraphs 2).card := by
  classical
  refine Finset.one_lt_card.mpr
    ⟨⊤, ?_, SimpleGraph.starGraph (0 : Fin 3), ?_, ?_⟩
  · simp [connectedGraphs]
  · simpa [connectedGraphs] using SimpleGraph.connected_starGraph (0 : Fin 3)
  · intro h
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 :=
      (SimpleGraph.top_adj _ _).mpr (by decide)
    rw [h, SimpleGraph.starGraph_adj] at hadj
    exact (by decide : ¬ ((1 : Fin 3) = 0 ∨ (2 : Fin 3) = 0)) hadj.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498843.main) := by
  intro h
  have he := congrArg (Polynomial.eval (1 : ℤ)) (h 2).2
  rw [distribution_eval_one, overlap_eval_one] at he
  have hcard : (1 : ℤ) < ((connectedGraphs 2).card : ℤ) := by
    exact_mod_cast one_lt_connected_card
  omega
