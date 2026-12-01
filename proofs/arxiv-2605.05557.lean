import OMAStatements.S_arxiv_2605_05557

open scoped ENNReal
open OMA.S_arxiv_2605_05557

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05557.main := by
  intro X Y S T F forward ε η scale scale_pos scale_finite forwardBudget forwardArea a x y
  constructor
  · simp only [sweptDistance, ENNReal.mul_iInf_of_ne scale_pos scale_finite, ENNReal.iInf_add]
    refine le_iInf fun p => ?_
    have hp : T.budget (forward p.1) ≤ a + ε :=
      (forwardBudget p.1).trans (add_le_add p.2 le_rfl)
    exact (iInf_le _ ⟨forward p.1, hp⟩).trans (forwardArea p.1)
  · intro G backward η' scale' scale'_pos scale'_finite backwardBudget backwardArea
      resource ax ay κx κy px py bx by' cx cy
    simp only [sweptDistance, ENNReal.mul_iInf_of_ne scale'_pos scale'_finite, ENNReal.iInf_add]
    refine le_iInf fun p => ?_
    have hback : S.budget (backward p.1) ≤ a + 2 * ε := calc
      S.budget (backward p.1) ≤ T.budget p.1 + ε := backwardBudget p.1
      _ ≤ (a + ε) + ε := add_le_add p.2 le_rfl
      _ = a + 2 * ε := by rw [two_mul, add_assoc]
    let q := S.concat (S.concat px (backward p.1)) py
    have hq : S.budget q ≤ a + 2 * ε := by
      dsimp only [q]
      rw [S.concat_budget, S.concat_budget, max_le_iff, max_le_iff]
      exact ⟨⟨bx.trans (add_le_add ax le_rfl), hback⟩, by'.trans (add_le_add ay le_rfl)⟩
    refine (iInf_le _ ⟨q, hq⟩).trans ?_
    change S.area q ≤ scale' * T.area p.1 + η' + κx + κy
    dsimp only [q]
    rw [S.concat_area, S.concat_area]
    calc
      S.area px + S.area (backward p.1) + S.area py ≤
          κx + (scale' * T.area p.1 + η') + κy :=
        add_le_add (add_le_add cx (backwardArea p.1)) cy
      _ = scale' * T.area p.1 + η' + κx + κy := by
        rw [add_comm κx (scale' * T.area p.1 + η')]
