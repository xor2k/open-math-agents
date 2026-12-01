import OMAStatements.S_mo_261512

open MeasureTheory Set OMA.S_mo_261512

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261512.main) := by
  classical
  intro h
  obtain ⟨E, hE, hhalf, hcompl, g, hmean, hflux⟩ :=
    h 1 4 (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt ((1 : ℝ) * 4) = 2 := by norm_num
  rw [hsqrt] at hflux
  have hg : g =ᵐ[cell] E.piecewise (fun _ => (2 : ℝ)) (fun _ => (1 / 2 : ℝ)) := by
    filter_upwards [hflux] with x hx
    by_cases hmem : x ∈ E
    · simpa [Set.piecewise, hmem] using hx
    · simp [Set.piecewise, hmem] at hx ⊢
      linarith
  have : IsFiniteMeasure cell := by
    unfold cell
    infer_instance
  -- Integrate the two constant pieces as in proofs/mo-262608.lean.
  rw [integral_congr_ae hg,
    integral_piecewise hE (integrable_const _).integrableOn (integrable_const _).integrableOn,
    setIntegral_const, setIntegral_const, hhalf, hcompl] at hmean
  norm_num [smul_eq_mul] at hmean
