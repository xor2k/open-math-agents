import OMAStatements.S_arxiv_1901_04855
import Mathlib

open Real Set

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j f) := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma bounded_of_continuous_hasCompactSupport {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) : ∃ B : ℝ, ∀ x : ℝ, |g x| ≤ B := by
  rcases hsupp.exists_pos_le_norm with ⟨R, hR, hzero⟩
  have hne : (Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hg.abs.continuousOn
  refine ⟨|g x₀|, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact hx₀ hx
  · have hRx : R ≤ ‖x‖ := by
      rw [Real.norm_eq_abs]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · exact (neg_le_abs x).trans' (by linarith)
      · exact (le_abs_self x).trans' (by linarith)
    rw [hzero x hRx, abs_zero]
    exact abs_nonneg _

private lemma bounded_iteratedDeriv {f : ℝ → ℝ} (hf_smooth : ∀ n : ℕ, ContDiff ℝ n f)
    (hf_supp : HasCompactSupport f) (j : ℕ) :
    ∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv j f x| ≤ B := by
  have hcont : Continuous (iteratedDeriv j f) := (hf_smooth j).continuous_iteratedDeriv j le_rfl
  exact bounded_of_continuous_hasCompactSupport hcont (hasCompactSupport_iteratedDeriv hf_supp j)

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hδ0 hδ1
  let fp : ℝ → ℝ := fun x => smoothTransition ((x + δ) / δ) * smoothTransition ((1 + δ - x) / δ)
  let fm : ℝ → ℝ := fun x => smoothTransition (x / δ) * smoothTransition ((1 - x) / δ)
  have hfp_smooth : ∀ n : ℕ, ContDiff ℝ n fp := fun n => by
    dsimp [fp]
    fun_prop
  have hfm_smooth : ∀ n : ℕ, ContDiff ℝ n fm := fun n => by
    dsimp [fm]
    fun_prop
  have hfp_supp : HasCompactSupport fp := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := 1 + δ)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 : (x + δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      simp [fp, smoothTransition.zero_of_nonpos h1] at hx
    · by_contra hlt
      push Not at hlt
      have h1 : (1 + δ - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      simp [fp, smoothTransition.zero_of_nonpos h1] at hx
  have hfm_supp : HasCompactSupport fm := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 : x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      simp [fm, smoothTransition.zero_of_nonpos h1] at hx
    · by_contra hlt
      push Not at hlt
      have h1 : (1 - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      simp [fm, smoothTransition.zero_of_nonpos h1] at hx
  refine ⟨fp, fm, hfp_smooth, hfm_smooth, hfp_supp, hfm_supp,
    bounded_iteratedDeriv hfp_smooth hfp_supp,
    bounded_iteratedDeriv hfm_smooth hfm_supp, ?_⟩
  intro x
  have hfp_nonneg : 0 ≤ fp x :=
    mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have hfp_le_one : fp x ≤ 1 :=
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)
  have hfm_nonneg : 0 ≤ fm x :=
    mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have hfm_le_one : fm x ≤ 1 :=
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1_{[δ, 1 - δ]} x ≤ fm x
    by_cases hx : x ∈ Icc δ (1 - δ)
    · rw [indicator_of_mem hx]
      have h1 : 1 ≤ x / δ := (one_le_div hδ0).2 hx.1
      have h2 : 1 ≤ (1 - x) / δ := (one_le_div hδ0).2 (by linarith [hx.2])
      simp [fm, smoothTransition.one_of_one_le h1, smoothTransition.one_of_one_le h2]
    · rw [indicator_of_notMem hx]
      exact hfm_nonneg
  · -- fm x ≤ 1_{[0, 1]} x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      exact hfm_le_one
    · rw [indicator_of_notMem hx]
      have hzero : fm x = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · have h1 : x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.le hδ0.le
          simp [fm, smoothTransition.zero_of_nonpos h1]
        · have h1 : (1 - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
          simp [fm, smoothTransition.zero_of_nonpos h1]
      linarith
  · -- 1_{[0, 1]} x ≤ fp x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have h1 : 1 ≤ (x + δ) / δ := (one_le_div hδ0).2 (by linarith [hx.1])
      have h2 : 1 ≤ (1 + δ - x) / δ := (one_le_div hδ0).2 (by linarith [hx.2])
      simp [fp, smoothTransition.one_of_one_le h1, smoothTransition.one_of_one_le h2]
    · rw [indicator_of_notMem hx]
      exact hfp_nonneg
  · -- fp x ≤ 1_{[-δ, 1 + δ]} x
    by_cases hx : x ∈ Icc (-δ) (1 + δ)
    · rw [indicator_of_mem hx]
      exact hfp_le_one
    · rw [indicator_of_notMem hx]
      have hzero : fp x = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · have h1 : (x + δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
          simp [fp, smoothTransition.zero_of_nonpos h1]
        · have h1 : (1 + δ - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
          simp [fp, smoothTransition.zero_of_nonpos h1]
      linarith
