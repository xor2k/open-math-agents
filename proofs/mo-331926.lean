import OMAStatements.S_mo_331926

open MeasureTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_331926

private theorem space_volume_univ (n : ℕ) (hn : 0 < n) :
    volume (univ : Set (Space n)) = ∞ := by
  change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) univ = ∞
  rw [Measure.pi_univ]
  simp [Finset.prod_const, hn.ne']

theorem OMA.solution : type_of% @OMA.S_mo_331926.main := by
  intro n hn
  rintro ⟨V, hV⟩
  have hzero : GlobalBV (fun _ : Space n ↦ (0 : ℝ)) := by
    refine ⟨by simp, 0, ?_⟩
    intros
    simp
  have hmod :
      modulus (fun _ : Space n ↦ (0 : ℝ)) = modulus (fun _ : Space n ↦ (1 : ℝ)) := by
    funext x ε
    unfold modulus
    simp only [sub_self]
  have hone : GlobalBV (fun _ : Space n ↦ (1 : ℝ)) :=
    (hV _ measurable_const).2 (hmod ▸ (hV _ measurable_const).1 hzero)
  have hfin := (integrable_const_iff_isFiniteMeasure one_ne_zero).1 hone.1
  exact hfin.measure_univ_lt_top.ne (space_volume_univ n hn)
