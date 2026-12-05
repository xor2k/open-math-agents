import OMAStatements.S_mo_297175

open MeasureTheory Set
open OMA.S_mo_297175 (mild)

private noncomputable def gaussian (ξ : ℝ) : ℝ := Real.exp (-(ξ ^ 2))

private noncomputable def forcing (s ξ : ℝ) : ℝ :=
  if s ∈ Icc (0 : ℝ) 1 then gaussian ξ else 0

private lemma continuous_gaussian : Continuous gaussian := by
  unfold gaussian
  fun_prop

private lemma memLp_gaussian : MemLp gaussian 2 volume := by
  apply (memLp_two_iff_integrable_sq continuous_gaussian.aestronglyMeasurable).2
  have hsq (ξ : ℝ) : gaussian ξ ^ 2 = Real.exp (-(2 : ℝ) * ξ ^ 2) := by
    rw [gaussian, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hsq]
  exact integrable_exp_neg_mul_sq (by norm_num)

private lemma measurable_forcing : Measurable (Function.uncurry forcing) := by
  exact Measurable.ite (measurableSet_Icc.preimage measurable_fst)
    (continuous_gaussian.measurable.comp measurable_snd) measurable_const

private lemma even_forcing (s ξ : ℝ) : forcing s (-ξ) = forcing s ξ := by
  simp [forcing, gaussian]

private lemma forcing_eq (s : ℝ) :
    forcing s = if s ∈ Icc (0 : ℝ) 1 then gaussian else 0 := by
  by_cases hs : s ∈ Icc (0 : ℝ) 1 <;> funext ξ <;> simp [forcing, hs]

private lemma memLp_forcing (s : ℝ) : MemLp (forcing s) 2 volume := by
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · simpa [forcing_eq, hs] using memLp_gaussian
  · simp [forcing_eq, hs]

private lemma memLp_time_norm :
    MemLp (fun s => (eLpNorm (forcing s) 2 volume).toReal) 2 (volume.restrict (Ici 0)) := by
  have hnorm : (fun s => (eLpNorm (forcing s) 2 volume).toReal) =
      (Icc (0 : ℝ) 1).indicator (fun _ => (eLpNorm gaussian 2 volume).toReal) := by
    funext s
    by_cases hs : s ∈ Icc (0 : ℝ) 1 <;> simp [forcing_eq, hs]
  rw [hnorm]
  exact (memLp_indicator_const 2 measurableSet_Icc _
    (Or.inr (by simp [Real.volume_Icc]))).mono_measure Measure.restrict_le_self

/-- On the support of the forcing, the mild integrand at time two is at least one. -/
private lemma one_le_mild (ξ : ℝ) : 1 ≤ mild forcing 2 ξ := by
  let kernel : ℝ → ℝ := fun s => Real.exp ((1 - s) * ξ ^ 2)
  have heq : mild forcing 2 ξ = ∫ s in (0 : ℝ)..1, kernel s := by
    unfold mild
    calc
      _ = ∫ s in (0 : ℝ)..2, ({s : ℝ | s ≤ 1}).indicator kernel s := by
        apply intervalIntegral.integral_congr
        intro s hs
        change Real.exp ((2 - s) * ξ ^ 2) * forcing s ξ = _
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
        by_cases hs1 : s ≤ 1
        · rw [show forcing s ξ = gaussian ξ by simp [forcing, hs.1, hs1],
            indicator_of_mem (show s ∈ {s : ℝ | s ≤ 1} from hs1), gaussian, ← Real.exp_add]
          dsimp [kernel]
          congr 1
          ring
        · have hs' : s ∉ Icc (0 : ℝ) 1 := fun hmem => hs1 hmem.2
          simp [forcing, hs', hs1]
      _ = _ := intervalIntegral.integral_indicator (by norm_num : (1 : ℝ) ∈ Icc 0 2)
  rw [heq]
  have hcont : Continuous kernel := by
    dsimp [kernel]
    fun_prop
  calc
    1 = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by norm_num [intervalIntegral.integral_const]
    _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun s hs =>
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg ξ))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297175.main) := by
  intro h
  obtain ⟨U, hU, _⟩ := h forcing measurable_forcing even_forcing memLp_forcing
    memLp_time_norm 2 (by norm_num)
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 volume :=
    (Lp.memLp U).mono' aestronglyMeasurable_const (hU.mono fun ξ hξ => by
      simpa only [norm_one, hξ] using one_le_mild ξ)
  have hfinite := (memLp_const_iff (by norm_num) (by simp)).1 hone
  simp at hfinite
