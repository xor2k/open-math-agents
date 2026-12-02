import OMAStatements.S_mo_359065

open Filter Finset OMA.S_mo_359065
open scoped Topology BigOperators

private theorem half_weight {n k : ℕ} (hk : k ≤ n) :
    weight n n k (1 / 2) 0 =
      (n.choose k : ℝ) * (n.descFactorial k : ℝ) * ((n : ℝ) / 2) ^ (n - k) := by
  rw [weight, if_pos hk]
  norm_num [div_eq_mul_inv]

-- The ratios of consecutive weights give a relation between the two moments.
private theorem weight_step {n k : ℕ} (hk : k < n) :
    ((k : ℝ) + 1) * ((n : ℝ) / 2) * weight n n (k + 1) (1 / 2) 0 =
      ((n : ℝ) - k)^2 * weight n n k (1 / 2) 0 := by
  have hchoose : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (n.choose k : ℝ) * ((n : ℝ) - k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hpow : ((n : ℝ) / 2) ^ (n - k) =
      ((n : ℝ) / 2) ^ (n - (k + 1)) * ((n : ℝ) / 2) := by
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ]
  rw [half_weight (Nat.succ_le_of_lt hk), half_weight hk.le,
    Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk.le, hpow]
  linear_combination
    ((n : ℝ) / 2) * ((n : ℝ) - k) * (n.descFactorial k : ℝ) *
      ((n : ℝ) / 2) ^ (n - (k + 1)) * hchoose

private theorem moment_identity (n : ℕ) :
    ((n : ℝ) / 2) * (∑ k ∈ range (n + 1), (k : ℝ) * weight n n k (1 / 2) 0) =
      ∑ k ∈ range (n + 1), ((n : ℝ) - k)^2 * weight n n k (1 / 2) 0 := by
  rw [mul_sum,
    sum_range_succ' (fun k : ℕ => ((n : ℝ) / 2) * ((k : ℝ) * weight n n k (1 / 2) 0)),
    sum_range_succ (fun k : ℕ => ((n : ℝ) - k)^2 * weight n n k (1 / 2) 0)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, sub_self, zero_pow (by decide : 2 ≠ 0),
    add_zero, Nat.cast_add, Nat.cast_one]
  refine sum_congr rfl fun k hk => ?_
  rw [← weight_step (mem_range.mp hk)]
  ring

-- The moment identity expresses the weighted sum of squared deviations from n/2
-- as a positive multiple of the excess of the first moment over (n/2) times the total weight.
private theorem half_lt_mean {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / 2 < mean n n (1 / 2) 0 := by
  let a : ℝ := (n : ℝ) / 2
  let w : ℕ → ℝ := fun k => weight n n k (1 / 2) 0
  let total : ℝ := ∑ k ∈ range (n + 1), w k
  let first : ℝ := ∑ k ∈ range (n + 1), (k : ℝ) * w k
  have ha : 0 < a := by dsimp [a]; positivity
  have hw (k : ℕ) (hk : k ∈ range (n + 1)) : 0 ≤ w k := by
    dsimp [w]
    rw [half_weight (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    positivity
  have hw0 : 0 < w 0 := by
    dsimp [w]
    rw [half_weight (Nat.zero_le n)]
    simpa [a] using pow_pos ha n
  have htotal : 0 < total := sum_pos' hw ⟨0, by simp, hw0⟩
  have hsquares : 0 < ∑ k ∈ range (n + 1), ((k : ℝ) - a)^2 * w k :=
    sum_pos' (fun k hk => mul_nonneg (sq_nonneg _) (hw k hk))
      ⟨0, by simp, by simpa using mul_pos (sq_pos_of_pos ha) hw0⟩
  have hmoment : a * first = ∑ k ∈ range (n + 1), ((n : ℝ) - k)^2 * w k :=
    moment_identity n
  have hsquare_eq :
      (∑ k ∈ range (n + 1), ((k : ℝ) - a)^2 * w k) = 3 * a * (first - a * total) := by
    calc
      _ = ∑ k ∈ range (n + 1),
          (((n : ℝ) - k)^2 * w k + (2 * a) * ((k : ℝ) * w k) - (3 * a^2) * w k) := by
        apply sum_congr rfl
        intro k _
        dsimp only [a]
        ring
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← hmoment]
        change a * first + 2 * a * first - 3 * a^2 * total = _
        ring
  rw [hsquare_eq] at hsquares
  change a < first / total
  exact (lt_div_iff₀ htotal).mpr
    (sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < 3 * a)).mp hsquares))

-- As Dieter Kadelka observed on MathOverflow 359065, zero perturbations would
-- force eventual exact equality at the unconditioned mean.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := by
  intro h
  have hratio : (fun n : ℕ => (n : ℝ) / n) =ᶠ[atTop] fun _ => (1 : ℝ) :=
    (eventually_ne_atTop (0 : ℕ)).mono fun n hn => div_self (Nat.cast_ne_zero.mpr hn)
  have hlimit : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' hratio.symm
  obtain ⟨C, _, hbound⟩ :=
    h (1 / 2) (by norm_num) (by norm_num) (fun _ => 0) id
      (by intro n; norm_num) tendsto_const_nhds hlimit
  obtain ⟨n, hn, hbound⟩ := ((eventually_gt_atTop (0 : ℕ)).and hbound).exists
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hstrict : (1 / 2 : ℝ) < mean n n (1 / 2) 0 / n := by
    apply (lt_div_iff₀ hn').mpr
    simpa [div_eq_mul_inv, mul_comm] using half_lt_mean hn
  have hself : (n : ℝ) / n = 1 := div_self hn'.ne'
  simp only [id_eq, hself, sub_self, abs_zero, add_zero, mul_zero] at hbound
  have hcenter : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hcenter, abs_of_pos (sub_pos.mpr hstrict)] at hbound
  exact (not_le_of_gt (sub_pos.mpr hstrict)) hbound
