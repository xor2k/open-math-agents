import OMAStatements.S_mo_280322

open OMA.S_mo_280322

namespace OMA

private def factor (n : ℤ) : ℚ := 1 - 1 / (n : ℚ) ^ 2

private def retention (n : ℤ) : List Bool → ℚ
  | [] => 1
  | b :: s => factor (n + stepSize b) * retention (n + stepSize b) s

private theorem step_bound (b : Bool) : -1 ≤ stepSize b := by
  cases b <;> norm_num [stepSize]

private theorem tail_bound (n : ℤ) (b : Bool) (s : List Bool)
    (h : (↑(b :: s).length : ℤ) < n) : (s.length : ℤ) < n + stepSize b := by
  have hb := step_bound b
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
  omega

private theorem factor_mono {n m : ℤ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    factor n ≤ factor m := by
  have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnmq : (n : ℚ) ≤ (m : ℚ) := by exact_mod_cast hnm
  have hsq : (n : ℚ) ^ 2 ≤ (m : ℚ) ^ 2 := by gcongr
  have hnpos : (0 : ℚ) < (n : ℚ) := by linarith
  exact sub_le_sub_left (one_div_le_one_div_of_le (pow_pos hnpos 2) hsq) 1

private theorem factor_nonneg {n : ℤ} (hn : 1 ≤ n) : 0 ≤ factor n := by
  have h := factor_mono (n := 1) (by norm_num) hn
  have hzero : factor 1 = 0 := by norm_num [factor]
  rwa [hzero] at h

private theorem retention_nonneg (n : ℤ) (s : List Bool) (h : (s.length : ℤ) < n) :
    0 ≤ retention n s := by
  induction s generalizing n with
  | nil => norm_num [retention]
  | cons b s ih =>
    have ht := tail_bound n b s h
    have hlen : 0 ≤ (s.length : ℤ) := by positivity
    exact mul_nonneg (factor_nonneg (by omega)) (ih _ ht)

-- The mean is preserved, and the expected value of p(1-p) is multiplied by factor.
private theorem moment_step (n c a k d : ℚ) (hn : n ≠ 0) (ht : n + d ≠ 0)
    (hd : d = 1 ∨ d = -1) :
    let moment := fun p : ℚ => a ^ 2 + (1 - 2 * a) * p - k * (p * (1 - p))
    (c / n) * moment ((c + d) / (n + d)) + (1 - c / n) * moment (c / (n + d)) =
      a ^ 2 + (1 - 2 * a) * (c / n) -
        ((1 - 1 / (n + d) ^ 2) * k) * ((c / n) * (1 - c / n)) := by
  rcases hd with rfl | rfl <;> dsimp <;> field_simp [hn, ht] <;> ring

private theorem average_moment (n c : ℤ) (a : ℚ) (s : List Bool)
    (h : (s.length : ℤ) < n) :
    average (fun r => (r - a) ^ 2) n c s =
      a ^ 2 + (1 - 2 * a) * fraction n c -
        retention n s * (fraction n c * (1 - fraction n c)) := by
  induction s generalizing n c with
  | nil => simp only [average, retention]; ring
  | cons b s ih =>
    have ht := tail_bound n b s h
    have hlen : 0 ≤ (s.length : ℤ) := by positivity
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
      omega)
    have hnext : ((n + stepSize b : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (show n + stepSize b ≠ 0 by omega)
    have hd : ((stepSize b : ℤ) : ℚ) = 1 ∨ ((stepSize b : ℤ) : ℚ) = -1 := by
      cases b <;> norm_num [stepSize]
    simp only [average, retention, ih _ _ ht, factor, fraction]
    push_cast at hnext ⊢
    exact moment_step _ _ _ _ _ hn hnext hd

-- The two orders meet at the same total and differ only in their first factor.
private theorem retention_swap (n : ℤ) (s : List Bool)
    (h : (s.length : ℤ) + 2 < n) :
    retention n (false :: true :: s) ≤ retention n (true :: false :: s) := by
  have hminus : n + -1 + 1 = n := by omega
  have hplus : n + 1 + -1 = n := by omega
  change factor (n + -1) * (factor (n + -1 + 1) * retention (n + -1 + 1) s) ≤
    factor (n + 1) * (factor (n + 1 + -1) * retention (n + 1 + -1) s)
  rw [hminus, hplus]
  have hlen : 0 ≤ (s.length : ℤ) := by positivity
  exact mul_le_mul_of_nonneg_right (factor_mono (by omega) (by omega))
    (mul_nonneg (factor_nonneg (by omega)) (retention_nonneg n s (by omega)))

private theorem retention_move (n : ℤ) (k : ℕ) (s : List Bool)
    (h : (k : ℤ) + (s.length : ℤ) + 1 < n) :
    retention n (List.replicate k false ++ true :: s) ≤
      retention n (true :: (List.replicate k false ++ s)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    calc
      retention n (false :: (List.replicate k false ++ true :: s)) ≤
          retention n (false :: true :: (List.replicate k false ++ s)) := by
        simp only [retention]
        have hlen : 0 ≤ (s.length : ℤ) := by positivity
        have hk : 0 ≤ (k : ℤ) := by positivity
        push_cast at h
        exact mul_le_mul_of_nonneg_left (ih _ (by simp [stepSize]; omega))
          (factor_nonneg (by simp [stepSize]; omega))
      _ ≤ retention n (true :: false :: (List.replicate k false ++ s)) := by
        apply retention_swap
        simp only [List.length_append, List.length_replicate, Nat.cast_add]
        push_cast at h
        omega

private theorem removalsFirst_length (s : List Bool) :
    (removalsFirst s).length = s.length := by
  induction s with
  | nil => simp [removalsFirst]
  | cons b s ih =>
    simp only [removalsFirst, List.length_append, List.length_replicate] at ih ⊢
    cases b <;> simp <;> omega

private theorem retention_sorted (n : ℤ) (s : List Bool) (h : (s.length : ℤ) < n) :
    retention n (removalsFirst s) ≤ retention n s := by
  induction s generalizing n with
  | nil => simp [removalsFirst]
  | cons b s ih =>
    have ht := tail_bound n b s h
    have hlen : 0 ≤ (s.length : ℤ) := by positivity
    have hfactor : 0 ≤ factor (n + stepSize b) := factor_nonneg (by omega)
    have hprepend : retention n (b :: removalsFirst s) ≤ retention n (b :: s) :=
      mul_le_mul_of_nonneg_left (ih _ ht) hfactor
    cases b with
    | false =>
      simpa [removalsFirst, List.replicate_succ] using hprepend
    | true =>
      apply le_trans _ hprepend
      have hs : s.count false + s.count true = s.length := by
        simpa only [removalsFirst, List.length_append, List.length_replicate]
          using removalsFirst_length s
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
      have hh : (s.count false : ℤ) + (s.count true : ℤ) + 1 < n := by
        rw [← Nat.cast_add, hs]
        exact h
      simpa [removalsFirst, List.replicate_succ] using
        retention_move n (s.count false) (List.replicate (s.count true) true) (by simpa using hh)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_280322.main := by
  intro n c schedule hcn hlength
  dsimp only
  have hn : (schedule.length : ℤ) < (n : ℤ) := by exact_mod_cast hlength
  have hsorted : ((removalsFirst schedule).length : ℤ) < (n : ℤ) := by
    simpa only [removalsFirst_length] using hn
  rw [average_moment _ _ _ _ hn, average_moment _ _ _ _ hsorted]
  have hnonneg : 0 ≤ fraction n c := by unfold fraction; positivity
  have hle : fraction n c ≤ 1 := by
    have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt hlength)
    unfold fraction
    push_cast
    exact (div_le_one hnpos).2 (by exact_mod_cast hcn)
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_right (retention_sorted _ _ hn)
      (mul_nonneg hnonneg (sub_nonneg.mpr hle))) _
