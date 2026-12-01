import OMAStatements.S_arxiv_1909_08360

open OMA.S_arxiv_1909_08360 Set

private lemma hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (a * x)) (Real.exp (a * t) * a) t :=
  (hasDerivAt_const_mul a).exp

private lemma hasDerivAt_vorticityFormula (ν lam w₀ forcing t : ℝ) :
    HasDerivAt (vorticityFormula ν lam w₀ forcing)
      (forcing * Real.exp (-lam * t) - ν * vorticityFormula ν lam w₀ forcing t) t := by
  have hν := hasDerivAt_exp_mul (-ν) t
  by_cases h : ν = lam
  · subst lam
    unfold vorticityFormula
    simp only [if_true]
    convert! (hν.mul_const w₀).add (((hasDerivAt_id' t).mul hν).mul_const forcing) using 1
    ring
  · unfold vorticityFormula
    simp only [if_neg h]
    have hlam := hasDerivAt_exp_mul (-lam) t
    convert! (hν.mul_const w₀).add ((hlam.sub hν).const_mul (forcing / (ν - lam))) using 1
    field_simp [sub_ne_zero.mpr h]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08360.main := by
  intro ν lam _ _ w₀ forcing W hW₀ hW t ht
  let V := vorticityFormula ν lam w₀ forcing
  let D := fun x => Real.exp (ν * x) * (W x - V x)
  have hD (x : ℝ) (hx : x ∈ Ici 0) : HasDerivWithinAt D 0 (Ici 0) x := by
    have hV := (hasDerivAt_vorticityFormula ν lam w₀ forcing x).hasDerivWithinAt (s := Ici 0)
    convert! (hasDerivAt_exp_mul ν x).hasDerivWithinAt.mul ((hW x hx).sub hV) using 1
    simp only [Pi.sub_apply]
    ring
  have hzero : D 0 = 0 := by
    simp [D, V, vorticityFormula, hW₀]
  have hconst : D t = D 0 := by
    refine constant_of_has_deriv_right_zero (a := 0) (b := t) ?_ ?_ t ⟨ht, le_rfl⟩
    · intro x hx
      exact (hD x hx.1).continuousWithinAt.mono fun _ hy => hy.1
    · intro x hx
      exact (hD x hx.1).mono (Ici_subset_Ici.mpr hx.1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hconst.trans hzero)).resolve_left (Real.exp_ne_zero _))
