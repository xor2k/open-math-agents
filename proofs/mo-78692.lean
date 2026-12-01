import OMAStatements.S_mo_78692

open Filter MvPolynomial OMA.S_mo_78692
open scoped Topology

private noncomputable def verticalLine (a : ℂ) : Ternary :=
  X 0 - C a * X 2

private lemma verticalLine_homogeneous (a : ℂ) : (verticalLine a).IsHomogeneous 1 :=
  (isHomogeneous_X ℂ 0).sub (isHomogeneous_C_mul_X a 2)

private lemma chart_verticalLine (a : ℂ) : chart 2 (verticalLine a) = X 0 - C a := by
  change bind₁ ((Fin.last 2).insertNth (α := fun _ => Poly) 1 X)
    (X 0 - C a * X (Fin.last 2)) = _
  have hzero : (Fin.last 2).insertNth (α := fun _ => Poly) 1 X 0 = X 0 := by
    simpa only [Fin.succAbove_last, Fin.castSucc_zero'] using
      Fin.insertNth_apply_succAbove (α := fun _ => Poly) (Fin.last 2) 1 X (0 : Fin 2)
  simp only [map_sub, map_mul, bind₁_X_right, bind₁_C_right, hzero,
    Fin.insertNth_apply_same, mul_one]

private lemma repeatedLine_singular (a b t : ℂ) :
    Singular ((X 0 - C a) ^ 2 * (X 0 - C b)) (![a, t] : Point) := by
  constructor
  · simp
  · intro i
    rw [pderiv_mul, pderiv_pow]
    simp

private lemma repeatedLine_not_listed (a b : ℂ) :
    ¬ Listed ((X 0 - C a) ^ 2 * (X 0 - C b)) (![a, 0] : Point) := by
  intro h
  have hc : Continuous (fun t : ℂ => (![a, t] : Point)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have ht : ∀ᶠ t : ℂ in 𝓝 0, t = 0 := by
    filter_upwards [hc.continuousAt.eventually h.1] with t ht
    simpa using congrFun (ht (repeatedLine_singular a b t)) (1 : Fin 2)
  have he : ∀ᶠ t : ℂ in 𝓝[≠] 0, t = 0 ∧ t ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds ht).and self_mem_nhdsWithin
  obtain ⟨t, hzero, hne⟩ := he.exists
  exact hne hzero

/-- Two imposed points always admit a cubic with a doubled line, which is singular
along that line. This is the low-degree nonreduced case in the MathOverflow discussion. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78692.main) := by
  intro h
  obtain ⟨H, ⟨p, hp⟩, hH⟩ := h 3 2 (by decide)
  let a := p 0 0
  let b := p 1 0
  let F := verticalLine a ^ 2 * verticalLine b
  have hhom : F.IsHomogeneous 3 :=
    ((verticalLine_homogeneous a).pow 2).mul (verticalLine_homogeneous b)
  have hne : F ≠ 0 := by
    intro hf
    have hz := congrArg (eval (![1, 0, 0] : Fin 3 → ℂ)) hf
    simp [F, verticalLine] at hz
  have hchart : chart 2 F = (X 0 - C a) ^ 2 * (X 0 - C b) := by
    calc
      chart 2 F = chart 2 (verticalLine a) ^ 2 * chart 2 (verticalLine b) := by
        simp only [F, chart, map_mul, map_pow]
      _ = _ := by rw [chart_verticalLine, chart_verticalLine]
  have hpoints (i : Fin 2) : eval (p i) (chart 2 F) = 0 := by
    rw [hchart]
    fin_cases i <;> simp [a, b]
  have hlisted := hH p hp F hhom hne hpoints 2 (![a, 0] : Point)
  rw [hchart] at hlisted
  exact repeatedLine_not_listed a b (hlisted (repeatedLine_singular a b 0))
