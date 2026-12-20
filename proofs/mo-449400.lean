import OMAStatements.S_mo_449400

open Set ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_449400.main := by
  intro n F y h1 h2 hc hF t ht
  have key : ∀ i (x z : Fin n → ℝ), x i = z i → y t x i = y t z i := by
    intro i x z hxz
    let w : ℝ → Fin n → ℝ := fun s => Function.update (y s z) i (y s x i)
    have hw : OMA.S_mo_449400.Solves F z w := by
      refine ⟨?_, ?_⟩
      · simp only [w, (h1 x).1, (h1 z).1]
        rw [hxz]; simp
      · intro s hs
        rw [hasDerivWithinAt_pi]
        intro j
        have hx := hasDerivWithinAt_pi.mp ((h1 x).2 s hs)
        have hz := hasDerivWithinAt_pi.mp ((h1 z).2 s hs)
        by_cases hj : j = i
        · subst hj
          have e : F (w s) j = F (y s x) j := hF j _ _ (by simp [w])
          rw [e]
          simpa [w] using hx j
        · have e : F (w s) j = F (y s z) j := hF j _ _ (by simp [w, hj])
          rw [e]
          simpa [w, hj] using hz j
    have := congrFun (h2 z w hw t ht) i
    simpa [w] using this
  let g : Fin n → ℝ → ℝ := fun i s => y t (fun _ => s) i
  have gc : ∀ i, Continuous (g i) := fun i =>
    (continuous_apply i).comp ((hc t ht).comp (continuous_pi fun _ => continuous_id))
  refine ⟨fun x => ∑ i, ∫ s in (0:ℝ)..(x i), g i s, fun x => ?_⟩
  refine HasFDerivAt.fun_sum (fun i _ => ?_)
  have h := ((gc i).integral_hasStrictDerivAt 0 (x i)).hasDerivAt
  have e : g i (x i) = y t x i := key i (fun _ => x i) x rfl
  rw [← e]
  exact h.comp_hasFDerivAt (f := fun x : Fin n → ℝ => x i) x (hasFDerivAt_apply i x)
