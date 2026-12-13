import OMAStatements.S_mo_261512

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261512.main) := by
  classical
  intro h
  obtain ⟨E, hE, h₁, h₂, g, hg, hflux⟩ :=
    h 1 4 (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt ((1 : ℝ) * 4) = 2 := by norm_num
  have : IsFiniteMeasure OMA.S_mo_261512.cell := by
    unfold OMA.S_mo_261512.cell
    infer_instance
  let f : ℝ → ℝ := E.indicator (fun _ => 2)
  let k : ℝ → ℝ := Eᶜ.indicator (fun _ => 1 / 2)
  have hfg : g =ᵐ[OMA.S_mo_261512.cell] f + k := by
    filter_upwards [hflux] with x hx
    rw [hsqrt] at hx
    by_cases he : x ∈ E
    · simpa [f, k, he] using hx
    · simp [he] at hx
      simp only [Pi.add_apply, f, k, indicator_of_notMem he,
        indicator_of_mem (show x ∈ Eᶜ from he), zero_add]
      linarith
  rw [integral_congr_ae hfg] at hg
  change (∫ x, f x + k x ∂OMA.S_mo_261512.cell) = 1 at hg
  rw [integral_add ((integrable_const _).indicator hE)
    ((integrable_const _).indicator hE.compl)] at hg
  change (∫ x, E.indicator (fun _ => (2 : ℝ)) x ∂OMA.S_mo_261512.cell) +
    (∫ x, Eᶜ.indicator (fun _ => (1 / 2 : ℝ)) x ∂OMA.S_mo_261512.cell) = 1 at hg
  rw [integral_indicator hE, integral_indicator hE.compl, integral_const, integral_const,
    measureReal_restrict_apply_univ, measureReal_restrict_apply_univ, h₁, h₂] at hg
  norm_num [smul_eq_mul] at hg
