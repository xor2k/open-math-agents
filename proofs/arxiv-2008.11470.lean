import OMAStatements.S_arxiv_2008_11470

open OMA.S_arxiv_2008_11470

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_11470.main := by
  intro z
  by_cases hz : z = 0
  · subst z
    simp
  rw [if_neg hz]
  let w : ℂ := (Real.pi : ℂ) * z
  let a : ℂ := Complex.I * w
  have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hz
  have ha : a ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
  rw [mul_assoc Complex.I (Real.pi : ℂ) z]
  change Complex.sin w / w =
    (∫ r in (-1 : ℝ)..1, Complex.exp (a * (r : ℂ))) / 2
  have hderiv (r : ℝ) :
      HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a)
        (Complex.exp (a * (r : ℂ))) r := by
    have hlin : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a r := by
      have hreal : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
        let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)
        have hL : (L : ℝ → ℂ) = (fun x : ℝ => (x : ℂ)) := by
          funext x
          simp [L, Complex.real_smul]
        simpa [hL] using (L.hasFDerivAt (x := r)).hasDerivAt
      simpa using hreal.const_mul a
    simpa [ha] using hlin.cexp.div_const a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hderiv r) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg]
  have hpos : a = w * Complex.I := mul_comm _ _
  have hneg : -a = -w * Complex.I := by rw [hpos, neg_mul]
  unfold Complex.sin
  rw [← hpos, ← hneg]
  dsimp only [a] at ha ⊢
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring
