import OMAStatements.S_mo_73015
import Mathlib

open MeasureTheory

private lemma taylor_remainder_bound_pointwise {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    {m x M : ℝ} (hM : ∀ t ∈ Set.uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - OMA.S_mo_73015.quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  by_cases hx : m = x
  · subst hx
    simp [OMA.S_mo_73015.quadraticTaylor]
  · have hcont : ContDiffOn ℝ (2 + 1 : ℕ) g (Set.uIcc m x) :=
      (hg.of_le le_top).contDiffOn
    obtain ⟨x', hx', hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := x) (x₀ := m) (n := 2) hx hcont
    have htay : taylorWithinEval g 2 (Set.uIcc m x) m x =
        OMA.S_mo_73015.quadraticTaylor g m x := by
      rw [taylor_within_apply]
      have hu : UniqueDiffOn ℝ (Set.uIcc m x) := uniqueDiffOn_uIcc hx
      have hm : m ∈ Set.uIcc m x := Set.left_mem_uIcc
      have heq : ∀ k : ℕ, iteratedDerivWithin k g (Set.uIcc m x) m = iteratedDeriv k g m := by
        intro k
        rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le le_top) hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        heq, iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two]
      norm_num [OMA.S_mo_73015.quadraticTaylor]
      ring
    rw [htay] at hrem
    have hx'_mem : x' ∈ Set.uIcc m x := Set.Ioo_subset_Icc_self hx'
    have hM' : |iteratedDeriv 3 g x'| ≤ M := hM x' hx'_mem
    norm_num [Nat.factorial] at hrem
    rw [hrem]
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc
      |iteratedDeriv 3 g x'| * |x - m| ^ 3 / 6
          ≤ M * |x - m| ^ 3 / 6 := by gcongr
      _ = M / 6 * |x - m| ^ 3 := by ring

theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM m
  have hX_sub : MemLp (fun ω => X ω - m) 3 μ := hX.sub (memLp_const m)
  have h_int_pow3 : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    simpa [Real.norm_eq_abs] using hX_sub.integrable_norm_pow (by norm_num)
  have h_int_r : Integrable (fun ω => M / 6 * |X ω - m| ^ 3) μ :=
    h_int_pow3.const_mul (M / 6)
  have h_int_sub : Integrable (fun ω => X ω - m) μ :=
    (hX_sub.mono_exponent (by norm_num : (1 : ENNReal) ≤ 3)).integrable le_rfl
  have h_int_pow2 : Integrable (fun ω => (X ω - m) ^ 2) μ := by
    have h2 : MemLp (fun ω => X ω - m) 2 μ := hX_sub.mono_exponent (by norm_num)
    simpa [Real.norm_eq_abs, sq_abs] using h2.integrable_norm_pow (by norm_num)
  have h_int_q : Integrable (fun ω => OMA.S_mo_73015.quadraticTaylor g m (X ω)) μ := by
    unfold OMA.S_mo_73015.quadraticTaylor
    exact ((integrable_const (g m)).add (h_int_sub.const_mul (deriv g m))).add
      (h_int_pow2.const_mul (iteratedDeriv 2 g m / 2))
  have h_ae_bd : ∀ᵐ ω ∂μ,
      |g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 := by
    filter_upwards [hM] with ω hω
    exact taylor_remainder_bound_pointwise hg hω
  have h_meas_g : AEStronglyMeasurable (fun ω => g (X ω)) μ :=
    hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have h_int_rem : Integrable (fun ω => g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)) μ := by
    refine h_int_r.mono' (h_meas_g.sub h_int_q.aestronglyMeasurable) ?_
    filter_upwards [h_ae_bd] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have h_int_g : Integrable (fun ω => g (X ω)) μ := by
    have heq : (fun ω => g (X ω)) =
        (fun ω => (g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)) +
          OMA.S_mo_73015.quadraticTaylor g m (X ω)) := by
      ext ω; ring
    rw [heq]
    exact h_int_rem.add h_int_q
  calc
    |(∫ ω, g (X ω) ∂μ) - (∫ ω, OMA.S_mo_73015.quadraticTaylor g m (X ω) ∂μ)|
        = |∫ ω, (g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)) ∂μ| := by
          rw [integral_sub h_int_g h_int_q]
    _ ≤ ∫ ω, |g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)| ∂μ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ω, (M / 6 * |X ω - m| ^ 3) ∂μ :=
          integral_mono_ae h_int_rem.abs h_int_r h_ae_bd
    _ = M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ :=
          integral_const_mul (M / 6) _
