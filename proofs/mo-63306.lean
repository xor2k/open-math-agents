import OMAStatements.S_mo_63306

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_63306.main := by
  intro W Y S R _ _ _ _ _ _ p hp hn k ε y₀ hm hy hc ext strong t
  -- As observed by Emil Jeřábek on MathOverflow, the extractor sees the marginal law of W.
  have h := strong (fun w => ∑ y, p w y)
    (fun w => Finset.sum_nonneg fun y _ => hp w y) hn hm.1 t
  have hsum (s : S) :
      (∑ y, ∑ w, if t s (ext w s) then p w y else 0) =
        ∑ w, if t s (ext w s) then ∑ y, p w y else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp_all
  simpa only [hsum] using h
