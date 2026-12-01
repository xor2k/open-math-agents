import OMAStatements.S_mo_192093
import Mathlib

open Filter Topology Finset OMA.S_mo_192093

private def endpoint : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 2) * ((k + 2) * (endpoint k + 1))

private def cutoff (k : ℕ) : ℕ := (k + 2) * (endpoint k + 1)

private lemma endpoint_succ (k : ℕ) : endpoint (k + 1) = (k + 2) * cutoff k := rfl

private lemma lt_cutoff (k : ℕ) : endpoint k < cutoff k := by
  unfold cutoff
  have h := Nat.le_mul_of_pos_left (endpoint k + 1) (show 0 < k + 2 by omega)
  omega

private lemma cutoff_le (k : ℕ) : cutoff k ≤ endpoint (k + 1) := by
  rw [endpoint_succ]
  exact Nat.le_mul_of_pos_left _ (by omega)

private lemma endpoint_strict : StrictMono endpoint :=
  strictMono_nat_of_lt_succ fun k => (lt_cutoff k).trans_le (cutoff_le k)

private lemma index_exists (i : ℕ) : ∃ k, i < endpoint (k + 1) :=
  ⟨i, Nat.lt_of_succ_le (endpoint_strict.id_le (i + 1))⟩

private noncomputable def blockValue (k : ℕ) : ℝ := if k % 2 = 0 then 0 else 1

private noncomputable def signal (i : ℕ) : ℝ := blockValue (Nat.find (index_exists i))

private lemma blockValue_unit (k : ℕ) : 0 ≤ blockValue k ∧ blockValue k ≤ 1 := by
  unfold blockValue
  split <;> norm_num

private lemma signal_unit (i : ℕ) : 0 ≤ signal i ∧ signal i ≤ 1 :=
  blockValue_unit _

private lemma signal_on_block {i k : ℕ} (hi : endpoint k ≤ i)
    (hj : i < endpoint (k + 1)) : signal i = blockValue k := by
  have hk : Nat.find (index_exists i) = k := by
    apply (Nat.find_eq_iff _).2
    refine ⟨hj, fun j hj' => not_lt_of_ge ?_⟩
    exact (endpoint_strict.monotone (by omega : j + 1 ≤ k)).trans hi
  rw [signal, hk]

private noncomputable def mean (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, f i) / n

private lemma mean_unit (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) :
    0 ≤ mean f n ∧ mean f n ≤ 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (hf i).1) (Nat.cast_nonneg n)
  by_cases hn : n = 0
  · simp [mean, hn]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (div_le_iff₀ hn').2
  calc
    (∑ i ∈ range n, f i) ≤ ∑ _i ∈ range n, (1 : ℝ) :=
      sum_le_sum fun i _ => (hf i).2
    _ = 1 * (n : ℝ) := by simp

private lemma abs_sub_le_one {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |a - b| ≤ 1 := by
  rcases ha with ⟨ha₀, ha₁⟩
  rcases hb with ⟨hb₀, hb₁⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A prefix of length m contributes at most m/n to the deviation of the mean. -/
private lemma mean_dist_le (f : ℕ → ℝ) (c e : ℝ) {m n : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (he : 0 ≤ e)
    (h₁ : ∀ i < m, |f i - c| ≤ 1)
    (h₂ : ∀ i ∈ Ico m n, |f i - c| ≤ e) :
    |mean f n - c| ≤ (m : ℝ) / n + e := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmean : mean f n - c = (∑ i ∈ range n, (f i - c)) / n := by
    rw [mean, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hprefix : (∑ i ∈ range m, |f i - c|) ≤ (m : ℝ) := calc
    _ ≤ ∑ _i ∈ range m, (1 : ℝ) := sum_le_sum fun i hi => h₁ i (mem_range.mp hi)
    _ = _ := by simp
  have htail : (∑ i ∈ Ico m n, |f i - c|) ≤ (n : ℝ) * e := calc
    _ ≤ ∑ _i ∈ Ico m n, e := sum_le_sum h₂
    _ = ((n - m : ℕ) : ℝ) * e := by simp [Nat.card_Ico, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n m) he
  have hsum : (∑ i ∈ range n, |f i - c|) ≤ (m : ℝ) + (n : ℝ) * e := by
    rw [← sum_range_add_sum_Ico _ hm]
    exact add_le_add hprefix htail
  rw [hmean, abs_div, abs_of_pos hn']
  calc
    _ ≤ ((m : ℝ) + (n : ℝ) * e) / n :=
      div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans hsum) hn'.le
    _ = _ := by field_simp

private lemma ratio_le {m n r : ℕ} (hn : 0 < n) (hr : 0 < r) (h : m * r ≤ n) :
    (m : ℝ) / n ≤ 1 / (r : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  apply (div_le_div_iff₀ hn' hr').2
  rw [one_mul]
  exact_mod_cast h

private lemma inner_mean_bound {k n : ℕ} (hn : cutoff k ≤ n) (hN : n ≤ endpoint (k + 1)) :
    |mean signal n - blockValue k| ≤ 1 / ((k + 2 : ℕ) : ℝ) := by
  have hn₀ : 0 < n := (Nat.zero_le _).trans_lt ((lt_cutoff k).trans_le hn)
  have he : endpoint k ≤ n := (lt_cutoff k).le.trans hn
  have h := mean_dist_le signal (blockValue k) 0 hn₀ he le_rfl
    (fun i _ => abs_sub_le_one (signal_unit i) (blockValue_unit k))
    (fun i hi => by
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      rw [signal_on_block hl (hu.trans_le hN), sub_self, abs_zero])
  rw [add_zero] at h
  refine h.trans (ratio_le hn₀ (by omega) ?_)
  calc
    endpoint k * (k + 2) ≤ (endpoint k + 1) * (k + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = cutoff k := Nat.mul_comm _ _
    _ ≤ n := hn

/-- At each block endpoint the iterated mean is close to the value on that block. -/
private lemma outer_mean_bound (k : ℕ) :
    |mean (fun i => mean signal (i + 1)) (endpoint (k + 1)) - blockValue k|
      ≤ 2 / ((k + 2 : ℕ) : ℝ) := by
  have hN : 0 < endpoint (k + 1) := (Nat.zero_le _).trans_lt (endpoint_strict (Nat.lt_succ_self k))
  have h := mean_dist_le (fun i => mean signal (i + 1)) (blockValue k)
    (1 / ((k + 2 : ℕ) : ℝ)) hN (cutoff_le k) (by positivity)
    (fun i _ => abs_sub_le_one (mean_unit signal signal_unit (i + 1)) (blockValue_unit k))
    (fun i hi => by
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      exact inner_mean_bound (by omega) (by omega))
  refine h.trans ?_
  have hratio : (cutoff k : ℝ) / endpoint (k + 1) ≤ 1 / ((k + 2 : ℕ) : ℝ) :=
    ratio_le hN (by omega) (by rw [endpoint_succ, Nat.mul_comm])
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
  exact add_le_add hratio le_rfl

private lemma iterated_mean_diverges (x : ℝ) :
    ¬ Tendsto (mean (fun i => mean signal (i + 1))) atTop (𝓝 x) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 8) (by norm_num)
  let k := 2 * (N + 4)
  have hk (j : ℕ) (hj : k ≤ j) :
      |mean (fun i => mean signal (i + 1)) (endpoint (j + 1)) - blockValue j| ≤ 1 / 4 := by
    refine (outer_mean_bound j).trans ?_
    have hj' : (8 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 8 ≤ j + 2 by dsimp [k] at hj; omega)
    apply (div_le_iff₀ (by positivity : 0 < ((j + 2 : ℕ) : ℝ))).mpr
    linarith
  have hdist (j : ℕ) (hj : k ≤ j) :
      |mean (fun i => mean signal (i + 1)) (endpoint (j + 1)) - x| < 1 / 8 := by
    rw [← Real.dist_eq]
    apply hN
    exact (show N ≤ j + 1 by dsimp [k] at hj; omega).trans (endpoint_strict.id_le (j + 1))
  have hclose (j : ℕ) (hj : k ≤ j) : |x - blockValue j| < 3 / 8 := by
    have hh := abs_sub_le x (mean (fun i => mean signal (i + 1)) (endpoint (j + 1))) (blockValue j)
    rw [abs_sub_comm x (mean (fun i => mean signal (i + 1)) (endpoint (j + 1)))] at hh
    linarith [hk j hj, hdist j hj]
  have hzero : blockValue k = 0 := if_pos (by dsimp [k]; omega)
  have hone : blockValue (k + 1) = 1 := if_neg (by dsimp [k]; omega)
  have h₀ := hclose k le_rfl
  have h₁ := hclose (k + 1) (Nat.le_succ k)
  rw [hzero] at h₀
  rw [hone] at h₁
  linarith [(abs_lt.mp h₀).2, (abs_lt.mp h₁).1]

private noncomputable def reset (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ j => if j = 0 then x else 1 - x

private lemma reset_unit {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (i j : Fin 2) :
    0 ≤ reset x i j ∧ reset x i j ≤ 1 := by
  rcases hx with ⟨h₀, h₁⟩
  unfold reset
  split <;> constructor <;> linarith

private lemma reset_row_sum (x : ℝ) (i : Fin 2) : ∑ j, reset x i j = 1 := by
  simp [Fin.sum_univ_two, reset]

private lemma reset_mul (x y : ℝ) : reset x * reset y = reset y := by
  ext i j
  simp only [Matrix.mul_apply, reset]
  rw [← sum_mul]
  simp [Fin.sum_univ_two]

private lemma reset_affine (r x y : ℝ) :
    (1 - r) • reset x + r • reset y = reset ((1 - r) * x + r * y) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, reset]
  split <;> ring

private noncomputable def transition (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - (n : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (n : ℝ)⁻¹ • reset (signal (n - 1))

private lemma transition_isTransition (n : ℕ) : IsTransition (transition n) := by
  have hw : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hc : 0 ≤ 1 - (n : ℝ)⁻¹ := by
    cases n with
    | zero => simp
    | succ n =>
      apply sub_nonneg.mpr
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
  constructor
  · intro i j
    simp only [transition, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : (0 : ℝ) ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      rw [Matrix.one_apply]
      split <;> norm_num
    exact add_nonneg (mul_nonneg hc hI)
      (mul_nonneg hw (reset_unit (signal_unit (n - 1)) i j).1)
  · intro i
    have hI : ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 1 := by
      fin_cases i <;> norm_num [Fin.sum_univ_two, Matrix.one_apply]
    simp only [transition, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum, reset_row_sum, hI]
    ring

private lemma transition_tendsto : Tendsto transition atTop (𝓝 1) := by
  have hw : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hreset : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * reset (signal (n - 1)) i j) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw ?_ ?_
    · intro n
      exact mul_nonneg (by positivity) (reset_unit (signal_unit _) _ _).1
    · intro n
      exact mul_le_of_le_one_right (by positivity) (reset_unit (signal_unit _) _ _).2
  have hI := ((tendsto_const_nhds (x := (1 : ℝ))).sub hw).mul
    (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℝ) i j))
  have hsum := hI.add hreset
  simpa [transition, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hsum

private lemma prodUpTo_succ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    prodUpTo M (n + 1) = prodUpTo M n * M (n + 1) := by
  simp [prodUpTo, List.range_succ, List.map_append, List.prod_append]

private lemma mean_succ (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    mean f (n + 1) =
      (1 - ((n + 1 : ℕ) : ℝ)⁻¹) * mean f n + ((n + 1 : ℕ) : ℝ)⁻¹ * f n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [mean, sum_range_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Each positive product has identical rows, with first entry equal to the running mean. -/
private lemma prodUpTo_transition (n : ℕ) :
    prodUpTo transition (n + 1) = reset (mean signal (n + 1)) := by
  induction n with
  | zero => simp [prodUpTo, transition, mean]
  | succ n ih =>
    rw [prodUpTo_succ, ih, mean_succ signal (Nat.succ_pos n)]
    rw [transition, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, reset_mul]
    rw [Nat.add_sub_cancel, reset_affine]

private lemma cesaro_entry (N : ℕ) :
    cesaro transition N 0 0 = mean (fun i => mean signal (i + 1)) N := by
  have hsum : (∑ i ∈ Icc 1 N, prodUpTo transition i 0 0) =
      ∑ i ∈ range N, prodUpTo transition (i + 1) 0 0 := by
    rw [range_eq_Ico, ← Ico_add_one_right_eq_Icc]
    simpa only [zero_add] using
      (sum_Ico_add' (fun i => prodUpTo transition i 0 0) 0 N 1).symm
  simp only [cesaro, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hsum,
    prodUpTo_transition, reset, if_true]
  exact (div_eq_inv_mul _ _).symm

theorem OMA.solution : type_of% @OMA.S_mo_192093.main := by
  refine ⟨transition, transition_isTransition, transition_tendsto, ?_⟩
  rintro ⟨L, hL⟩
  have hentry := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL 0) 0
  exact iterated_mean_diverges (L 0 0) (by simpa only [cesaro_entry] using hentry)
