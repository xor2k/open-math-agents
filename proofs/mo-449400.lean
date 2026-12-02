import OMAStatements.S_mo_449400

open Set ContinuousLinearMap
open OMA.S_mo_449400

theorem OMA.solution : type_of% @OMA.S_mo_449400.main := by
  intro n F y hsol huniq hcont hF t ht
  -- Splicing in a trajectory with the same initial coordinate preserves the ODE.
  have hcoord (i : Fin n) (x z : Fin n → ℝ) (h : x i = z i) :
      y t x i = y t z i := by
    let u (s : ℝ) (j : Fin n) := if j = i then y s z j else y s x j
    have hu : Solves F x u := by
      constructor
      · funext j
        by_cases hj : j = i
        · subst j
          simpa [u, (hsol z).1] using h.symm
        · simp [u, hj, (hsol x).1]
      · intro s hs
        apply hasDerivWithinAt_pi.mpr
        intro j
        by_cases hj : j = i
        · subst j
          rw [hF i (u s) (y s z) (by simp [u])]
          simpa [u] using (hasDerivWithinAt_pi.mp ((hsol z).2 s hs) i)
        · rw [hF j (u s) (y s x) (by simp [u, hj])]
          simpa [u, hj] using (hasDerivWithinAt_pi.mp ((hsol x).2 s hs) j)
    simpa [u] using (congrFun (huniq x u hu t ht) i).symm
  let g (i : Fin n) (r : ℝ) : ℝ := y t (fun _ => r) i
  have hg (i : Fin n) : Continuous (g i) :=
    (continuous_apply i).comp ((hcont t ht).comp (continuous_pi fun _ => continuous_id))
  -- Sum the scalar primitives after composing each with its coordinate projection.
  refine ⟨fun x => ∑ i, ∫ r in (0 : ℝ)..x i, g i r, ?_⟩
  intro x
  apply HasFDerivAt.fun_sum
  intro i _
  have hprim := intervalIntegral.integral_hasDerivAt_right
    ((hg i).intervalIntegrable 0 (x i)) ((hg i).stronglyMeasurableAtFilter _ _) (hg i).continuousAt
  have hgi : y t x i = g i (x i) := hcoord i x (fun _ => x i) rfl
  rw [hgi]
  exact hprim.comp_hasFDerivAt x (proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
