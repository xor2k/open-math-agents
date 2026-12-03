import OMAStatements.S_arxiv_2206_05177

open MvPolynomial OMA.S_arxiv_2206_05177

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05177.main := by
  intro N i hi f h
  let a : Fin N := ⟨i, by omega⟩
  let b : Fin N := ⟨i + 1, hi⟩
  have hab : a ≠ b := by
    intro heq
    have hval := congrArg Fin.val heq
    change i = i + 1 at hval
    omega
  have hinj : Function.Injective (emb N) := IsFractionRing.injective _ _
  have hden : emb N (X a - X b) ≠ 0 := by
    intro hzero
    have heq : (X a : MvPolynomial (Fin N) Kqt) - X b = 0 :=
      hinj (hzero.trans (map_zero (emb N)).symm)
    exact hab (X_injective (sub_eq_zero.mp heq))
  -- adapted from `mvP6_ne_zero` in proofs/mo-269299.lean
  have hnum : emb N (C tpar * X a - X b) ≠ 0 := by
    intro hzero
    have heq : C tpar * X a - X b = 0 := hinj (hzero.trans (map_zero (emb N)).symm)
    -- At this specialization the numerator is −1.
    have heval := congrArg (eval fun j : Fin N => if j = b then (1 : Kqt) else 0) heq
    simp [hab] at heval
  have hprod :
      emb N (C tpar * X a - X b) / emb N (X a - X b) *
        (emb N (rename (Equiv.swap a b) f) - emb N f) = 0 := by
    apply add_left_cancel (a := emb N (C tpar * f))
    exact h.trans (add_zero _).symm
  exact hinj (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (div_ne_zero hnum hden)))
