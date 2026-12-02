import OMAStatements.S_mo_20326

/-!
The MathOverflow comments of Jonas Meyer and Charlie Frohman identify the Abel-summable
boundary and the absolutely convergent interior.
https://mathoverflow.net/questions/20326/lacunar-series-with-an-interesting-in-formula-symmetry
-/

open Filter
open scoped Topology
open OMA.S_mo_20326

private lemma interior_exponent_le (m n : ℕ) : m + n + 2 ≤ (m + 2) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos : 0 < (m + 2) ^ (n + 1) := by positivity
    calc
      m + n.succ + 2 ≤ (m + 2) ^ (n + 1) * 2 := by omega
      _ ≤ (m + 2) ^ (n + 1) * (m + 2) := Nat.mul_le_mul_left _ (by omega)

private lemma norm_term_le {q : ℂ} {r : ℝ} (hqr : ‖q‖ ≤ r) (hr : r ≤ 1) (p : ℕ × ℕ) :
    ‖term q (p.1 + 2) (p.2 + 1)‖ ≤ r ^ (p.1 + p.2 + 2) := by
  calc
    ‖term q (p.1 + 2) (p.2 + 1)‖ = ‖q‖ ^ ((p.1 + 2) ^ (p.2 + 1)) := by
      simp only [term, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ ≤ r ^ ((p.1 + 2) ^ (p.2 + 1)) := pow_le_pow_left₀ (norm_nonneg q) hqr _
    _ ≤ r ^ (p.1 + p.2 + 2) :=
      pow_le_pow_of_le_one ((norm_nonneg q).trans hqr) hr (interior_exponent_le p.1 p.2)

private lemma summable_geometric_prod {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun p : ℕ × ℕ => r ^ (p.1 + p.2 + 2)) := by
  have h := summable_geometric_of_lt_one hr hr'
  have hnonneg : 0 ≤ (fun n : ℕ => r ^ n) := fun n => pow_nonneg hr n
  simpa only [pow_add] using (h.mul_of_nonneg h hnonneg hnonneg).mul_right (r ^ 2)

private lemma summable_norm_terms {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ => ‖term q (p.1 + 2) (p.2 + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le le_rfl hq.le)
    (summable_geometric_prod (norm_nonneg q) hq)

private lemma tendsto_boundary (q : ℂ) :
    Tendsto (fun r : ℝ => ∑' n : ℕ, (-1 : ℂ) ^ n * q * (r : ℂ) ^ n)
      (𝓝[<] 1) (𝓝 (q / 2)) := by
  have hden : ContinuousAt (fun r : ℝ => 1 + (r : ℂ)) 1 :=
    continuousAt_const.add Complex.continuous_ofReal.continuousAt
  have hquot : ContinuousAt (fun r : ℝ => q / (1 + (r : ℂ))) 1 :=
    continuousAt_const.div hden (by norm_num)
  have hlim : Tendsto (fun r : ℝ => q / (1 + (r : ℂ))) (𝓝[<] 1) (𝓝 (q / 2)) := by
    simpa only [Complex.ofReal_one, one_add_one_eq_two] using
      hquot.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hnorm : ‖-(r : ℂ)‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] using hr.2
  calc
    q / (1 + (r : ℂ)) = q * ∑' n : ℕ, (-(r : ℂ)) ^ n := by
      rw [tsum_geometric_of_norm_lt_one hnorm, sub_neg_eq_add, div_eq_mul_inv]
    _ = ∑' n : ℕ, (-1 : ℂ) ^ n * q * (r : ℂ) ^ n := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← neg_one_mul (r : ℂ), mul_pow]
      ac_rfl

private lemma term_at_zero (m n : ℕ) : term 0 (m + 2) (n + 1) = 0 := by
  simp [term, zero_pow (show (m + 2) ^ (n + 1) ≠ 0 by positivity)]

private lemma tendsto_abelValue : Tendsto abelValue (𝓝 0) (𝓝 0) := by
  have hnear : ∀ᶠ q : ℂ in 𝓝 0, ‖q‖ < 1 / 2 :=
    (tendsto_norm (x := (0 : ℂ))).eventually_lt_const (by norm_num)
  -- As in proofs/mo-202158.lean, a summable majorant allows the termwise limit.
  have hprod :
      Tendsto (fun q : ℂ => ∑' p : ℕ × ℕ, term q (p.1 + 2) (p.2 + 1))
        (𝓝 0) (𝓝 (∑' p : ℕ × ℕ, term 0 (p.1 + 2) (p.2 + 1))) := by
    apply tendsto_tsum_of_dominated_convergence
      (summable_geometric_prod (r := 1 / 2) (by norm_num) (by norm_num))
    · intro p
      change ContinuousAt (fun q : ℂ => term q (p.1 + 2) (p.2 + 1)) 0
      unfold term
      fun_prop
    · filter_upwards [hnear] with q hq p
      exact norm_term_le hq.le (by norm_num) p
  have hinterior :
      Tendsto (fun q : ℂ => ∑' m : ℕ, ∑' n : ℕ, term q (m + 2) (n + 1)) (𝓝 0) (𝓝 0) := by
    simp only [term_at_zero, tsum_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hnear] with q hq
    have hq' : ‖q‖ < 1 := hq.trans (by norm_num)
    exact (summable_norm_terms hq').of_norm.tsum_prod
  have hhalf : Tendsto (fun q : ℂ => q / 2) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun q : ℂ => q / 2) 0 := continuousAt_id.div_const _
    simpa only [zero_div] using h.tendsto
  unfold abelValue
  simpa only [add_zero] using hhalf.add hinterior

theorem OMA.solution : type_of% @OMA.S_mo_20326.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    have h := summable_norm_terms hq
    exact ⟨h, (Summable.tsum_comm (f := fun m n : ℕ => term q (m + 2) (n + 1)) h.of_norm).symm⟩
  · exact tendsto_boundary
  · simp [abelValue, term_at_zero]
  · exact tendsto_abelValue
