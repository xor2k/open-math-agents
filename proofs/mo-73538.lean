import OMAStatements.S_mo_73538

open OMA.S_mo_73538

private lemma evalLine (p : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    (linePolynomial p x v).eval t = MvPolynomial.eval (x + t • v) p := by
  let e := Polynomial.evalRingHom t
  change e (p.eval₂ Polynomial.C _) = _
  have hC : e.comp Polynomial.C = RingHom.id ℝ := by
    ext r
    exact Polynomial.eval_C
  rw [MvPolynomial.eval₂_comp_left, hC, MvPolynomial.eval₂_id]
  have hcoords : (e ∘ fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) =
      x + t • v := by
    funext i
    change (Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X).eval t =
      x i + t * v i
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_C_mul, Polynomial.eval_X,
      mul_comm (v i) t]
  rw [hcoords]

-- adapted from `oddsEntropy_convex` in proofs/mo-138395.lean
private lemma convexEval (q : Polynomial ℝ) (h : ∀ t, 0 ≤ q.derivative.derivative.eval t) :
    ConvexOn ℝ Set.univ q.eval := by
  have hderiv : deriv q.eval = q.derivative.eval :=
    funext fun t => q.deriv
  apply convexOn_of_deriv2_nonneg' convex_univ
  · exact q.differentiableOn
  · rw [hderiv]
    exact q.derivative.differentiableOn
  · intro t _
    change 0 ≤ deriv (deriv q.eval) t
    rw [hderiv, Polynomial.deriv]
    exact h t

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := by
  intro p h a
  have hp : ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x p) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht hst
    have hline := convexEval (linePolynomial p x (y - x)) (h x (y - x))
    have hsegment := hline.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) hs ht hst
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, evalLine,
      zero_smul, add_zero, one_smul, add_sub_cancel] at hsegment
    have hpoint : x + t • (y - x) = s • x + t • y := by
      rw [← show 1 - t = s by linarith, sub_smul, one_smul, smul_sub]
      abel
    simpa only [hpoint, smul_eq_mul] using hsegment
  simpa using hp.convex_le a
