import OMAStatements.S_mo_441273

namespace OMA.P_mo_441273

open Set
open scoped ContDiff

private noncomputable def profile (x : ℝ) : ℝ := 1 - Real.smoothTransition x

private lemma profile_smooth : ContDiff ℝ ∞ profile :=
  contDiff_const.sub Real.smoothTransition.contDiff

private lemma profile_left {x : ℝ} (hx : x ≤ 0) : profile x = 1 := by
  simp [profile, Real.smoothTransition.zero_of_nonpos hx]

private lemma profile_right {x : ℝ} (hx : 1 ≤ x) : profile x = 0 := by
  simp [profile, Real.smoothTransition.one_of_one_le hx]

private lemma profile_bound (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖iteratedDeriv n profile x‖ ≤ B := by
  have hcont := (contDiff_infty.mp profile_smooth n).continuous_iteratedDeriv' n
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hB : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max M 1, hB, fun x => ?_⟩
  have hleft : EqOn profile (fun _ => 1) (Iio 0) := fun _ hx =>
    profile_left (mem_Iio.mp hx).le
  have hright : EqOn profile (fun _ => 0) (Ioi 1) := fun _ hx =>
    profile_right (mem_Ioi.mp hx).le
  by_cases hx : x < 0
  · rw [hleft.iteratedDeriv_of_isOpen isOpen_Iio n hx, iteratedDeriv_const]
    split <;> simp [hB.le]
  by_cases hx' : 1 < x
  · rw [hright.iteratedDeriv_of_isOpen isOpen_Ioi n hx']
    simp [hB.le]
  exact (hM x ⟨le_of_not_gt hx, le_of_not_gt hx'⟩).trans (le_max_left _ _)

private lemma translated_cutoff : S_mo_441273.Cutoff 1 (fun v t => profile (t - v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact profile_smooth.comp (contDiff_id.sub contDiff_const)
  · intro t
    exact profile_smooth.comp (contDiff_const.sub contDiff_id)
  · intro v t _ ht
    exact profile_left (sub_nonpos.mpr ht.le)
  · intro v t ht
    exact profile_right (by linarith)
  · intro n
    obtain ⟨B, hB, hbound⟩ := profile_bound n
    refine ⟨B, hB, fun v t => ?_⟩
    simpa only [iteratedDeriv_comp_sub_const, one_pow, div_one] using hbound (t - v)

/-- A cutoff of width one must change by one over an endpoint interval of length three. -/
private lemma no_endpoint_bound {w : ℝ → ℝ → ℝ} (hw : S_mo_441273.Cutoff 1 w) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ v t : ℝ, 1 < v → ‖deriv (fun x => w x t) v‖ ≤ C / v := by
  rintro ⟨C, hC, hbound⟩
  let a := 3 * C + 2
  let t := a + 2
  have hs := hw.2.1 t
  have h₀ : w a t = 0 := hw.2.2.2.1 a t (by dsimp [t]; linarith)
  have h₁ : w (a + 3) t = 1 := hw.2.2.1 (a + 3) t (by dsimp [t, a]; linarith)
    (by dsimp [t]; linarith)
  obtain ⟨v, hv, heq⟩ := exists_deriv_eq_slope (fun x => w x t) (b := a + 3)
    (a := a) (by linarith) hs.continuous.continuousOn
    (hs.differentiable (by simp)).differentiableOn
  have hva : a < v := hv.1
  have hv₁ : 1 < v := by dsimp [a] at hva; linarith
  have hslope : deriv (fun x => w x t) v = 1 / 3 := by
    rw [heq, h₀, h₁]
    congr 1 <;> ring
  have hsmall : C / v < 1 / 3 := by
    apply (div_lt_iff₀ (zero_lt_one.trans hv₁)).mpr
    dsimp [a] at hva
    linarith
  have h := hbound v t hv₁
  rw [hslope, Real.norm_of_nonneg (by norm_num)] at h
  exact (not_lt_of_ge h) hsmall

end OMA.P_mo_441273

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro h
  exact P_mo_441273.no_endpoint_bound P_mo_441273.translated_cutoff
    (h 1 zero_lt_one _ P_mo_441273.translated_cutoff)
