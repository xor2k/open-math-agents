import OMAStatements.S_mo_287690

open OMA.S_mo_287690

private theorem returns_unique {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ} {g : ℝ → ℝ}
    {h : List (ℝ × ℝ)} {p p' : ℝ × ℝ}
    (hp : Returns step g h p) (hp' : Returns step g h p') : p = p' := by
  induction hp generalizing p' with
  | done hs =>
      cases hp' with
      | done hs' => exact Sum.inl.inj (hs.symm.trans hs')
      | query hs' _ => cases hs.symm.trans hs'
  | query hs _ ih =>
      cases hp' with
      | done hs' => cases hs.symm.trans hs'
      | query hs' hr' =>
          cases Sum.inr.inj (hs.symm.trans hs')
          exact ih hr'

/-- Agreement with the identity below a bound on the queries preserves the run. -/
private theorem returns_of_agrees_below {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ}
    {h : List (ℝ × ℝ)} {p : ℝ × ℝ} (hr : Returns step (fun q => q) h p) :
    ∃ M : ℝ, ∀ g : ℝ → ℝ, (∀ q ≤ M, g q = q) → Returns step g h p := by
  induction hr with
  | done hs => exact ⟨0, fun _ _ => Returns.done hs⟩
  | @query h p q hs _ ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max q M, fun g hg => Returns.query hs ?_⟩
      rw [hg q (le_max_left q M)]
      exact hM g (fun t ht => hg t (ht.trans (le_max_right q M)))

theorem OMA.solution : type_of% @OMA.S_mo_287690.main := by
  intro ε hε hstep
  obtain ⟨step, hstep⟩ := hstep
  obtain ⟨p, hr, hbest⟩ := hstep (fun q => q)
  have hid : ErrorBound (fun q => q) 1 0 0 := by
    intro x _
    simp
  have hp : ErrorBound (fun q => q) p.1 p.2 ε := by
    simpa only [zero_add] using hbest 1 0 0 hid
  obtain ⟨M, hM⟩ := returns_of_agrees_below hr
  let B : ℝ := max M (2 * ε + 1)
  have hB : 2 * ε + 1 ≤ B := le_max_right _ _
  let g : ℝ → ℝ := fun q => if q ≤ B then q else q - B
  have hret : Returns step g [] p := by
    apply hM
    intro q hq
    exact if_pos (hq.trans (le_max_left M (2 * ε + 1)))
  have hzero : ErrorBound g 1 B 0 := by
    intro x hx
    simp [g, hx.not_ge]
  obtain ⟨p', hr', hbest'⟩ := hstep g
  rw [← returns_unique hret hr'] at hbest'
  let x : ℝ := B + ε + 1
  have hx : 0 < x := by dsimp [x]; linarith
  have herr : |x - (p.1 * x + p.2)| ≤ ε := hp x hx
  have ht : ¬ p.1 * x + p.2 ≤ B := by
    have hupper := (abs_le.mp herr).2
    dsimp [x] at hupper ⊢
    linarith
  have hshift := hbest' 1 B 0 hzero x hx
  simp only [g, if_neg ht, zero_add] at hshift
  linarith [(abs_le.mp herr).1, (abs_le.mp hshift).2]
