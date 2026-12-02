import OMAStatements.S_oeis_a168317
import Mathlib

/-! The full triangular kernel gives a second-order recurrence, and the deleted terms
are supported below the midpoint, where their contribution is exponentially smaller. -/

namespace OMA.A168317Aux
open OMA.S_oeis_a168317 Filter Topology

-- adapted from `etab_length` in proofs/oeis-a168260.lean
private lemma tab_length (m : ℕ) : (tab m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tab, ih]

-- adapted from `etab_getD_stable` in proofs/oeis-a168260.lean
private lemma tab_getD (m k : ℕ) (hk : k ≤ m) : (tab m).getD k 0 = a k := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · rw [← ih (by omega), tab, List.getD_append _ _ _ _ (by rw [tab_length]; omega)]
    · have : k = m + 1 := by omega
      subst this; rfl

-- adapted from `e_succ` in proofs/oeis-a168260.lean
private lemma a_succ (m : ℕ) : a (m + 1) = ∑ k ∈ Finset.range (m + 1), T m k * a k := by
  have h : a (m + 1) = ∑ k ∈ Finset.range (m + 1), T m k * (tab m).getD k 0 := by
    rw [a, tab, List.getD_append_right _ _ _ _ (by rw [tab_length])]
    simp [tab_length]
  rw [h]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [tab_getD m k (by simp at hk; omega)]

-- adapted from `M_eq` in proofs/oeis-a168260.lean
private lemma fullKernel (n j : ℕ) :
    (∑ k ∈ Finset.range (n + 1), if j ≤ k then (1 : ℕ) else 0) = n + 1 - j := by
  rw [Finset.sum_boole]
  have h : (Finset.range (n + 1)).filter (fun k => j ≤ k) = Finset.Icc j n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  simp only [h, Nat.card_Icc, Nat.cast_id]

private lemma kernel_le (n j : ℕ) : T n j ≤ n + 1 - j := by
  unfold T
  rw [← fullKernel]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : j ≤ k
  · simp only [B, if_pos hk]
    split_ifs <;> decide
  · simp [B, hk]

private lemma kernel_eq (n j : ℕ) (hj : (n + 1) / 2 ≤ j) :
    T n j = n + 1 - j := by
  unfold T
  rw [← fullKernel]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases h : j ≤ k
  · simp [B, h, show (n + 1) / 2 ≤ k by omega, show k ≤ n by omega,
      show (k + 1) / 2 ≤ j by omega]
  · simp [B, h]

private lemma T_diag (m : ℕ) : T m m = 1 := by
  rw [kernel_eq m m (by omega)]
  omega

private lemma a_le_succ (m : ℕ) : a m ≤ a (m + 1) := by
  rw [a_succ, Finset.sum_range_succ, T_diag, one_mul]
  exact Nat.le_add_left _ _

private lemma a_pos (m : ℕ) : 0 < a m := by
  induction m with
  | zero => decide
  | succ m ih => exact lt_of_lt_of_le ih (a_le_succ m)

private lemma a_mono : Monotone a := monotone_nat_of_le_succ a_le_succ

-- adapted from `L_three` in proofs/oeis-a168314.lean
private lemma a_three (m : ℕ) (hm : 1 ≤ m) : 3 * a m ≤ a (m + 2) := by
  rw [a_succ (m + 1), Finset.sum_range_succ, T_diag, one_mul]
  have h : T (m + 1) m * a m ≤ ∑ j ∈ Finset.range (m + 1), T (m + 1) j * a j :=
    Finset.single_le_sum (f := fun j => T (m + 1) j * a j) (fun _ _ => Nat.zero_le _)
      (show m ∈ Finset.range (m + 1) from by simp)
  rw [kernel_eq (m + 1) m (by omega), show m + 1 + 1 - m = 2 by omega] at h
  have := a_le_succ m
  omega

-- adapted from `L_pow` in proofs/oeis-a168314.lean
private lemma a_pow (m k : ℕ) (hm : 1 ≤ m) : 3 ^ k * a m ≤ a (m + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := a_three (m + 2 * k) (by omega)
    rw [show m + 2 * (k + 1) = m + 2 * k + 2 by omega, pow_succ]
    nlinarith

private noncomputable def A (n : ℕ) : ℝ := a n

private lemma A_pos (n : ℕ) : 0 < A n := by
  unfold A
  exact_mod_cast a_pos n

private lemma A_mono : Monotone A := fun _ _ h => by
  unfold A
  exact_mod_cast a_mono h

private noncomputable def s1 (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), A k

private noncomputable def s2 (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), s1 k

-- adapted from `s1_succ` in proofs/oeis-a168260.lean
private lemma s1_succ (n : ℕ) : s1 (n + 1) = s1 n + A (n + 1) := by
  unfold s1
  rw [Finset.sum_range_succ]

-- adapted from `s2_succ` in proofs/oeis-a168260.lean
private lemma s2_succ (n : ℕ) : s2 (n + 1) = s2 n + s1 (n + 1) := by
  unfold s2
  rw [Finset.sum_range_succ]

-- adapted from `dsum` in proofs/oeis-a168260.lean
private lemma dsum (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((n : ℝ) + 1 - j) * A j = s2 n := by
  induction n with
  | zero => simp [s2, s1]
  | succ n ih =>
    rw [Finset.sum_range_succ, s2_succ, ← ih]
    have h : ∑ j ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ) + 1 - j) * A j =
        ∑ j ∈ Finset.range (n + 1), ((n : ℝ) + 1 - j) * A j + s1 n := by
      rw [s1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    rw [h, s1_succ]
    push_cast
    ring

private noncomputable def defect (n : ℕ) : ℝ := s2 n - A (n + 1)

private lemma defect_sum (n : ℕ) :
    defect n = ∑ j ∈ Finset.range (n + 1), ((n : ℝ) + 1 - j - T n j) * A j := by
  unfold defect
  rw [← dsum, show A (n + 1) = ∑ j ∈ Finset.range (n + 1), (T n j : ℝ) * A j by
    simp only [A, a_succ, Nat.cast_sum, Nat.cast_mul]]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private lemma defect_nonneg (n : ℕ) : 0 ≤ defect n := by
  rw [defect_sum]
  refine Finset.sum_nonneg (fun j hj => mul_nonneg ?_ (A_pos j).le)
  have h := kernel_le n j
  rw [Finset.mem_range] at hj
  have h' : (T n j : ℝ) ≤ ((n + 1 - j : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (show j ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one] at h'
  linarith

private lemma defect_le (n : ℕ) : defect n ≤ ((n : ℝ) + 1)^2 * A ((n + 1) / 2) := by
  rw [defect_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range (n + 1), ((n : ℝ) + 1) * A ((n + 1) / 2) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases h : (n + 1) / 2 ≤ j
      · have he := kernel_eq n j h
        rw [he, Nat.cast_sub (show j ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one, sub_self, zero_mul]
        exact mul_nonneg (by positivity) (A_pos _).le
      · apply mul_le_mul
        · linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (T n j)]
        · exact A_mono (by omega)
        · exact (A_pos j).le
        · positivity
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_add]; ring

-- adapted from `e_three` in proofs/oeis-a168260.lean
private lemma rec3 (n : ℕ) :
    A (n + 3) = 3 * A (n + 2) - A (n + 1) +
      (2 * defect (n + 1) - defect n - defect (n + 2)) := by
  have h1 := s1_succ (n + 1)
  have h2 := s2_succ n
  have h3 := s2_succ (n + 1)
  unfold defect
  linarith

private lemma normalized_defect_le (n i : ℕ) (hi : i ≤ n + 2) :
    defect i / A (n + 2) ≤ 36 * ((n / 4 : ℕ) + 1 : ℝ)^2 / (3 : ℝ)^(n / 4) := by
  let q := n / 4
  let j := (n + 3) / 2
  change defect i / A (n + 2) ≤ 36 * ((q : ℝ) + 1)^2 / (3 : ℝ)^q
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hg : 3 ^ q * a j ≤ a (n + 2) :=
    (a_pow j q hj).trans (a_mono (by dsimp [j, q]; omega))
  have hg' : (3 : ℝ)^q * A j ≤ A (n + 2) := by
    unfold A
    exact_mod_cast hg
  have hn' : i + 1 ≤ 6 * (q + 1) := by dsimp [q]; omega
  have hn'' : (i : ℝ) + 1 ≤ 6 * ((q : ℝ) + 1) := by exact_mod_cast hn'
  have hd : defect i ≤ (36 * ((q : ℝ) + 1)^2) * A j := calc
    defect i ≤ ((i : ℝ) + 1)^2 * A ((i + 1) / 2) := defect_le i
    _ ≤ (6 * ((q : ℝ) + 1))^2 * A j :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hn'' 2)
        (A_mono (by dsimp [j]; omega)) (A_pos _).le (by positivity)
    _ = _ := by ring
  rw [div_le_div_iff₀ (A_pos (n + 2)) (show 0 < (3 : ℝ)^q by positivity)]
  calc
    defect i * 3^q ≤ (36 * ((q : ℝ) + 1)^2 * A j) * 3^q :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = (36 * ((q : ℝ) + 1)^2) * (3^q * A j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg' (by positivity)

private lemma normalized_defect_tendsto (t : ℕ) (ht : t ≤ 2) :
    Tendsto (fun n : ℕ => defect (n + t) / A (n + 2)) atTop (𝓝 0) := by
  have h₁ := (tendsto_add_atTop_nat 1).comp
    (Nat.tendsto_div_const_atTop (by decide : (4 : ℕ) ≠ 0))
  have h₂ := ((tendsto_pow_const_div_const_pow_of_one_lt 2
    (show (1 : ℝ) < 3 by norm_num)).comp h₁).const_mul 108
  have h₃ : Tendsto (fun n : ℕ => 36 * ((n / 4 : ℕ) + 1 : ℝ)^2 / (3 : ℝ)^(n / 4))
      atTop (𝓝 0) := by
    rw [mul_zero] at h₂
    refine h₂.congr (fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ (3 : ℝ) (n / 4)]
    rw [← div_div]
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃
    (fun n => div_nonneg (defect_nonneg _) (A_pos _).le)
    (fun n => normalized_defect_le n (n + t) (by omega))

private noncomputable def err (n : ℕ) : ℝ :=
  (2 * defect (n + 1) - defect n - defect (n + 2)) / A (n + 2)

private lemma err_tendsto : Tendsto err atTop (𝓝 0) := by
  have h1 := (normalized_defect_tendsto 1 (by decide)).const_mul 2
  have h0 := normalized_defect_tendsto 0 (by decide)
  have h2 := normalized_defect_tendsto 2 (by decide)
  have h := (h1.sub h0).sub h2
  simp only [mul_zero, sub_zero] at h
  refine h.congr (fun n => ?_)
  simp only [err, sub_div, mul_div_assoc, Nat.add_zero]

-- adapted from `contract` in proofs/oeis-a168314.lean
private lemma contract (u e : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hstep : ∀ n, u (n + 1) ≤ u n / 2 + e n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at he ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := he (ε / 4) (by linarith)
  have key : ∀ k, u (N + k) ≤ u N * (1 / 2 : ℝ)^k + ε / 2 := by
    intro k
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have h1 := hstep (N + k)
      have h2 := hN (N + k) (by omega)
      rw [Real.dist_eq, sub_zero] at h2
      have h3 := (le_abs_self (e (N + k))).trans_lt h2
      rw [show N + (k + 1) = N + k + 1 by omega, pow_succ]
      linarith
  have hpow : Tendsto (fun k : ℕ => u N * (1 / 2 : ℝ)^k) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul (u N)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨K, hK⟩ := hpow (ε / 2) (by linarith)
  refine ⟨N + K, fun n hn => ?_⟩
  let k := n - N
  have hnk : N + k = n := by dsimp [k]; omega
  have hk := hK k (by omega)
  rw [Real.dist_eq, sub_zero] at hk ⊢
  rw [abs_of_nonneg (hu n)]
  have := key k
  rw [hnk] at this
  linarith [le_abs_self (u N * (1 / 2 : ℝ)^k)]

private noncomputable def ratio (n : ℕ) : ℝ := A (n + 1) / A n

private lemma ratio_ge_one (n : ℕ) : 1 ≤ ratio n := by
  exact (one_le_div (A_pos n)).mpr (A_mono (by omega))

private lemma ratio_rec (n : ℕ) :
    ratio (n + 2) = 3 - 1 / ratio (n + 1) + err n := by
  unfold ratio err
  rw [one_div_div]
  change A (n + 3) / A (n + 2) = _
  rw [rec3 n, add_div, sub_div, mul_div_cancel_right₀ _ (A_pos (n + 2)).ne']

private noncomputable def root : ℝ := ((1 + Real.sqrt 5) / 2)^2

private lemma root_ge_two : 2 ≤ root := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h : 1 ≤ Real.sqrt 5 := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 5 by norm_num)
    rwa [Real.sqrt_one] at h
  unfold root
  nlinarith

private lemma root_fix : root = 3 - 1 / root := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h : root = (3 + Real.sqrt 5) / 2 := by unfold root; nlinarith
  have hp : root ≠ 0 := by linarith [root_ge_two]
  field_simp [hp]
  rw [h]
  nlinarith

-- adapted from `step` in proofs/oeis-a168314.lean
private lemma ratio_step (n : ℕ) :
    |ratio (n + 2) - root| ≤ |ratio (n + 1) - root| / 2 + |err n| := by
  let x := ratio (n + 1)
  have hx : 1 ≤ x := ratio_ge_one _
  have hr := root_ge_two
  have hx0 : x ≠ 0 := by linarith
  have hr0 : root ≠ 0 := by linarith
  have hmul : 2 ≤ x * root := calc
    2 ≤ root := hr
    _ ≤ x * root := by
      simpa using mul_le_mul_of_nonneg_right hx (show 0 ≤ root by linarith)
  have hmul' : 0 < x * root := by linarith
  have heq : ratio (n + 2) - root = (x - root) / (x * root) + err n := by
    rw [ratio_rec]
    change 3 - 1 / x + err n - root = _
    have hf := root_fix
    have hdiff : 1 / root - 1 / x = (x - root) / (x * root) := by
      field_simp [hx0, hr0]
    linarith
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_div, abs_of_pos hmul', div_le_div_iff₀ hmul' (show (0 : ℝ) < 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left hmul (abs_nonneg _)

private lemma ratio_tendsto : Tendsto ratio atTop (𝓝 root) := by
  have he : Tendsto (fun n => |err n|) atTop (𝓝 0) := by simpa using err_tendsto.abs
  have h := contract (fun n => |ratio (n + 1) - root|) (fun n => |err n|)
    (fun _ => abs_nonneg _) ratio_step he
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using h

end OMA.A168317Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a168317.main := by
  exact OMA.A168317Aux.ratio_tendsto
