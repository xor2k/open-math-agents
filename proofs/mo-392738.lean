import OMAStatements.S_mo_392738
open OMA.S_mo_392738
open Filter Set
open scoped Topology

def mo392738Bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

lemma mo392738Cutoff :
    ContDiff ℝ (⊤ : ℕ∞) mo392738Bump ∧ HasCompactSupport mo392738Bump ∧
    (∀ t, 0 ≤ mo392738Bump t ∧ mo392738Bump t ≤ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) (1/2), mo392738Bump t = 1) := by
  refine ⟨mo392738Bump.contDiff, mo392738Bump.hasCompactSupport,
    fun t => ⟨mo392738Bump.nonneg, mo392738Bump.le_one⟩, ?_⟩
  intro t ht
  apply mo392738Bump.one_of_mem_closedBall
  change dist t 0 ≤ (1 : ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2]

lemma mo392738Floor :
    Tendsto (fun ε : ℝ => ⌊1 / ε⌋₊) (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.2
  intro N
  have hp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 / ((N : ℝ) + 1) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hlt] with ε hε hlt
  change 0 < ε at hε
  apply Nat.le_floor
  apply (le_div_iff₀ hε).2
  have hmul := (lt_div_iff₀ hp).1 hlt
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]

lemma mo392738Connected : IsConnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
  apply isConnected_compl_singleton_of_one_lt_rank
  rw [Complex.rank_real_complex]
  norm_num

lemma mo392738Analytic :
    AnalyticOnNhd ℂ (fun z : ℂ => (1 - z)⁻¹) ({(1 : ℂ)}ᶜ : Set ℂ) := by
  intro z hz
  have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hz))
  exact ((analyticAt_const (v := (1 : ℂ))).sub analyticAt_id).inv hne

lemma mo392738Series (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ := by
  exact hasSum_geometric_of_norm_lt_one hz

lemma mo392738Diverges (ψ : ℝ → ℝ) (hψ : ∀ t, 0 ≤ ψ t) :
    ¬ Tendsto (fun ε : ℝ => ∑ n ∈ Finset.range (⌊1 / ε⌋₊ + 1),
      (ψ (ε * (n : ℝ)) : ℂ) * (1 : ℂ) * (2 : ℂ) ^ n)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (2 : ℂ))⁻¹)) := by
  intro h
  have hcont : Continuous Complex.re := Complex.continuous_re
  have hlim := (hcont.tendsto ((1 - (2 : ℂ))⁻¹)).comp h
  have hneg : ((1 - (2 : ℂ))⁻¹).re < 0 := by norm_num
  have hev := hlim.eventually (Iio_mem_nhds hneg)
  obtain ⟨ε, hε⟩ := hev.exists
  change (∑ n ∈ Finset.range (⌊1 / ε⌋₊ + 1),
      (ψ (ε * (n : ℝ)) : ℂ) * (1 : ℂ) * (2 : ℂ) ^ n).re < 0 at hε
  have hs : 0 ≤ (∑ n ∈ Finset.range (⌊1 / ε⌋₊ + 1),
      (ψ (ε * (n : ℝ)) : ℂ) * (1 : ℂ) * (2 : ℂ) ^ n).re := by
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro n hn
    have he : (ψ (ε * (n : ℝ)) : ℂ) * (1 : ℂ) * (2 : ℂ) ^ n =
        ((ψ (ε * (n : ℝ)) * (2 : ℝ) ^ n : ℝ) : ℂ) := by
      push_cast
      rw [mul_one]
    rw [he, Complex.ofReal_re]
    exact mul_nonneg (hψ _) (by positivity)
  exact (not_lt_of_ge hs) hε

theorem OMA.solution : type_of% @OMA.S_mo_392738.main := by
  obtain ⟨hc, hs, hb, ho⟩ := mo392738Cutoff
  refine ⟨mo392738Bump, fun ε => ⌊1 / ε⌋₊, fun _ => 1, {(1 : ℂ)}ᶜ,
    fun z => (1 - z)⁻¹, 2, hc, hs, hb, ho, fun _ _ => rfl,
    mo392738Floor, isClosed_singleton.isOpen_compl, mo392738Connected, ?_,
    mo392738Analytic, ?_, ?_, ?_, mo392738Diverges _ (fun t => (hb t).1)⟩
  · intro z hz
    simp only [mem_compl_iff, mem_singleton_iff]
    intro he
    rw [he, norm_one] at hz
    exact (lt_irrefl _) hz
  · intro z hz
    simpa only [one_mul] using mo392738Series z hz
  · simp
  · norm_num
