import OMAStatements.S_mo_362866

namespace OMA.Mo362866

open OMA.S_mo_362866
open Filter
open scoped Interval

private lemma moment_split (q : ℝ) {n : ℕ} (hn : 0 < n) :
    moment q n = 1 + ∑ j ∈ Finset.Ico 1 n, ((j + 1 : ℕ) : ℝ) ^ q := by
  have hsplit : insert 0 (Finset.Ico 1 n) = Finset.Ico 0 n := by
    simpa using Finset.insert_Ico_add_one_left_eq_Ico hn
  rw [moment, ← hsplit, Finset.sum_insert (by simp)]
  simp

private lemma one_le_moment (q : ℝ) {n : ℕ} (hn : 0 < n) : 1 ≤ moment q n := by
  rw [moment_split q hn, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma moment_upper {q : ℝ} (hq₁ : -1 < q) (hq₂ : q < 0)
    {n : ℕ} (hn : 0 < n) : moment q n ≤ (n : ℝ) ^ (q + 1) / (q + 1) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ q) (Set.Icc (1 : ℝ) (n : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy hq₂.le
  calc
    moment q n = 1 + ∑ j ∈ Finset.Ico 1 n, ((j + 1 : ℕ) : ℝ) ^ q :=
      moment_split q hn
    _ ≤ 1 + ∫ x in (1 : ℝ)..(n : ℝ), x ^ q := by
      have hsum := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x ^ q)
        (a := 1) (b := n) hn (by simpa only [Nat.cast_one] using hanti)
      simpa only [Nat.cast_one] using add_le_add_right hsum (1 : ℝ)
    _ = 1 + ((n : ℝ) ^ (q + 1) - 1) / (q + 1) := by
      rw [integral_rpow (Or.inl hq₁), Real.one_rpow]
    _ ≤ (n : ℝ) ^ (q + 1) / (q + 1) := by
      rw [sub_div]
      have h : (1 : ℝ) ≤ 1 / (q + 1) :=
        (le_div_iff₀ (by linarith)).2 (by linarith)
      linarith

private lemma ratio_lower {q : ℝ} (hq₁ : -1 < q) (hq₂ : q < 0)
    {n : ℕ} (hn : 0 < n) :
    (q + 1) * (n : ℝ) ^ (-q) ≤ (n : ℝ) / lehmer q n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < q + 1 := by linarith
  have hm : 0 < moment q n := zero_lt_one.trans_le (one_le_moment q hn)
  have he : -q + (q + 1) = 1 := by ring
  have hp : (n : ℝ) ^ (-q) * (n : ℝ) ^ (q + 1) = n := by
    rw [← Real.rpow_add hnR, he, Real.rpow_one]
  rw [lehmer, div_div_eq_mul_div, le_div_iff₀ hm]
  calc
    (q + 1) * (n : ℝ) ^ (-q) * moment q n
      ≤ (q + 1) * (n : ℝ) ^ (-q) * ((n : ℝ) ^ (q + 1) / (q + 1)) :=
        mul_le_mul_of_nonneg_left (moment_upper hq₁ hq₂ hn)
          (mul_nonneg hq.le (Real.rpow_nonneg hnR.le _))
    _ = (n : ℝ) ^ (-q) * (n : ℝ) ^ (q + 1) := by
      field_simp
    _ = n := hp
    _ ≤ (n : ℝ) * moment (q - 1) n := by
      simpa using mul_le_mul_of_nonneg_left (one_le_moment (q - 1) hn) hnR.le

private lemma divisor_sum_le_sq (n : ℕ) : (∑ d ∈ n.divisors, (d : ℝ)) ≤ (n : ℝ) ^ 2 := by
  calc
    (∑ d ∈ n.divisors, (d : ℝ)) ≤ ∑ _ ∈ n.divisors, (n : ℝ) :=
      Finset.sum_le_sum fun _ hd => Nat.cast_le.mpr (Nat.divisor_le hd)
    _ = (n.divisors.card : ℝ) * n := by simp
    _ ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.card_divisors_le_self n))
        (Nat.cast_nonneg n)

end OMA.Mo362866

open OMA.S_mo_362866 OMA.Mo362866 Filter

theorem OMA.solution : type_of% @OMA.S_mo_362866.main := by
  intro q hq₁ hq₂
  have hq : 0 < q + 1 := by linarith
  have hsmall := (isLittleO_log_rpow_atTop (neg_pos.mpr hq₂)).bound
    (show 0 < (q + 1) / 4 by positivity)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun x : ℝ => (q + 1) * x ^ (-q)) atTop atTop :=
    (tendsto_rpow_atTop (neg_pos.mpr hq₂)).const_mul_atTop hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hcast.eventually hsmall).and ((hpower.comp hcast).eventually_ge_atTop (Real.exp 1)))
  refine ⟨max N 2, by omega, ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hpos : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hr := ratio_lower hq₁ hq₂ hpos
  have hlog_bound : Real.log (n : ℝ) ≤ ((q + 1) / 4) * (n : ℝ) ^ (-q) := by
    have h := (hN n hnN).1
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnR.le _)] at h
    exact (le_abs_self _).trans h
  have hlog_lt : 2 * Real.log (n : ℝ) < (n : ℝ) / lehmer q n := by
    have hp : 0 < (q + 1) * (n : ℝ) ^ (-q) := mul_pos hq (Real.rpow_pos_of_pos hnR _)
    linarith
  have he : Real.exp 1 ≤ (n : ℝ) / lehmer q n := (hN n hnN).2.trans hr
  have hlog : 1 ≤ Real.log ((n : ℝ) / lehmer q n) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le he)).2 he
  calc
    (∑ d ∈ n.divisors, (d : ℝ)) ≤ (n : ℝ) ^ 2 := divisor_sum_le_sq n
    _ = Real.exp (2 * Real.log (n : ℝ)) := by
      rw [two_mul, Real.exp_add, Real.exp_log hnR, pow_two]
    _ < Real.exp ((n : ℝ) / lehmer q n) := Real.exp_lt_exp.mpr hlog_lt
    _ ≤ Real.exp ((n : ℝ) / lehmer q n) * Real.log ((n : ℝ) / lehmer q n) := by
      simpa using mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
