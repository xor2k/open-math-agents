import OMAStatements.S_oeis_a367083

/-!
Logarithmic comparison gives the ranks of the powers of three in the merge.
The floor structure of those ranks encodes the successive runs and their frequencies.
-/

namespace A367083Proof

open OMA.S_oeis_a367083

/-! Rational bounds for the slopes. -/

private lemma log4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

private lemma alpha_gt (p q : ℕ) (hq : 0 < q) (h : 4^p < 3^q) : (p:ℝ)/q < alpha := by
  have h1 : Real.log ((4:ℝ)^p) < Real.log ((3:ℝ)^q) := by
    apply Real.log_lt_log (by positivity)
    exact_mod_cast h
  rw [Real.log_pow, Real.log_pow] at h1
  unfold alpha
  rw [div_lt_div_iff₀ (by exact_mod_cast hq) log4_pos]
  linarith

private lemma alpha_lt (p q : ℕ) (hq : 0 < q) (h : 3^q < 4^p) : alpha < (p:ℝ)/q := by
  have h1 : Real.log ((3:ℝ)^q) < Real.log ((4:ℝ)^p) := by
    apply Real.log_lt_log (by positivity)
    exact_mod_cast h
  rw [Real.log_pow, Real.log_pow] at h1
  unfold alpha
  rw [div_lt_div_iff₀ log4_pos (by exact_mod_cast hq)]
  linarith

private lemma pow_ineq1 : (4 : ℕ) ^ 527 < 3 ^ 665 := by
  have h₄ : (4 : ℕ) ^ 527 = (4 ^ 200) ^ 2 * 4 ^ 127 := by rw [← pow_mul, ← pow_add]
  have h₃ : (3 : ℕ) ^ 665 = (3 ^ 200) ^ 3 * 3 ^ 65 := by rw [← pow_mul, ← pow_add]
  rw [h₄, h₃]
  norm_num

private lemma pow_ineq2 : (3 : ℕ) ^ 612 < 4 ^ 485 := by
  have h₃ : (3 : ℕ) ^ 612 = (3 ^ 200) ^ 3 * 3 ^ 12 := by rw [← pow_mul, ← pow_add]
  have h₄ : (4 : ℕ) ^ 485 = (4 ^ 200) ^ 2 * 4 ^ 85 := by rw [← pow_mul, ← pow_add]
  rw [h₃, h₄]
  norm_num

private lemma alpha_bounds : (527:ℝ)/665 < alpha ∧ alpha < (485:ℝ)/612 :=
  ⟨alpha_gt 527 665 (by norm_num) pow_ineq1, alpha_lt 485 612 (by norm_num) pow_ineq2⟩

private lemma beta_bounds : (127:ℝ)/612 < beta ∧ beta < (138:ℝ)/665 := by
  obtain ⟨h1, h2⟩ := alpha_bounds
  unfold beta; constructor <;> linarith

private lemma beta_pos : 0 < beta := by linarith [beta_bounds.1]

private lemma c_bounds : (665:ℝ)/138 < c ∧ c < (612:ℝ)/127 := by
  obtain ⟨h1, h2⟩ := beta_bounds
  unfold c
  constructor
  · rw [lt_one_div (by norm_num) beta_pos]; norm_num; linarith
  · rw [one_div_lt beta_pos (by norm_num)]; norm_num; linarith

private lemma delta_bounds : (23:ℝ)/127 < delta ∧ delta < (25:ℝ)/138 := by
  obtain ⟨h1, h2⟩ := c_bounds
  unfold delta; constructor <;> linarith

private lemma delta_pos : 0 < delta := by linarith [delta_bounds.1]

private lemma eps_bounds : (13:ℝ)/25 < eps ∧ eps < (12:ℝ)/23 := by
  obtain ⟨h1, h2⟩ := delta_bounds
  unfold eps
  constructor
  · have : (138:ℝ)/25 < 1/delta := by
      rw [lt_one_div (by norm_num) delta_pos]; norm_num; linarith
    linarith
  · have : 1/delta < (127:ℝ)/23 := by
      rw [one_div_lt delta_pos (by norm_num)]; norm_num; linarith
    linarith

private lemma zeta_bounds : (11:ℝ)/23 < zeta ∧ zeta < (12:ℝ)/25 := by
  obtain ⟨h1, h2⟩ := eps_bounds
  unfold zeta; constructor <;> linarith

private lemma zeta_pos : 0 < zeta := by linarith [zeta_bounds.1]

private lemma omega_bounds : (1:ℝ)/12 < omegaSlope ∧ omegaSlope < (1:ℝ)/11 := by
  obtain ⟨h1, h2⟩ := zeta_bounds
  unfold omegaSlope
  constructor
  · have : (25:ℝ)/12 < 1/zeta := by
      rw [lt_one_div (by norm_num) zeta_pos]; norm_num; linarith
    linarith
  · have : 1/zeta < (23:ℝ)/11 := by
      rw [one_div_lt zeta_pos (by norm_num)]; norm_num; linarith
    linarith

private lemma omega_pos : 0 < omegaSlope := by linarith [omega_bounds.1]

private lemma omega_inv_bounds : (11 : ℝ) < 1 / omegaSlope ∧ 1 / omegaSlope < 12 := by
  constructor
  · exact (lt_one_div (by norm_num) omega_pos).mpr omega_bounds.2
  · exact (one_div_lt omega_pos (by norm_num)).mpr omega_bounds.1

/-! Floor differences and complementary Beatty sequences. -/

private noncomputable def ceilMul (s : ℝ) (i : ℕ) : ℕ := ⌈(i : ℝ) * s⌉₊

private lemma ceilMul_bounds {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    (i : ℝ) * s ≤ (ceilMul s i : ℝ) ∧ (ceilMul s i : ℝ) < (i : ℝ) * s + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg i) hs)⟩

@[simp] private lemma F_zero (s : ℝ) : F s 0 = 0 := by simp [F]

@[simp] private lemma hit_zero (s : ℝ) : hit s 0 = 0 := F_zero _

private lemma F_bounds {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    (F s i : ℝ) ≤ (i : ℝ) * s ∧ (i : ℝ) * s < (F s i : ℝ) + 1 :=
  (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg i) hs)).mp rfl

private lemma F_mono {s : ℝ} (hs : 0 ≤ s) : Monotone (F s) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hs)

private lemma F_step {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (i : ℕ) :
    F s (i + 1) = F s i ∨ F s (i + 1) = F s i + 1 := by
  have hlo : F s i ≤ F s (i + 1) := F_mono hs (Nat.le_succ i)
  have hhi : F s (i + 1) ≤ F s i + 1 := by
    change ⌊((i + 1 : ℕ) : ℝ) * s⌋₊ ≤ ⌊(i : ℝ) * s⌋₊ + 1
    rw [Nat.cast_add, Nat.cast_one, ← Nat.floor_add_one (mul_nonneg (Nat.cast_nonneg i) hs)]
    apply Nat.floor_mono
    linarith [add_mul (i : ℝ) 1 s]
  omega

private lemma F_add_nat {s : ℝ} (hs : 0 ≤ s) (m i : ℕ) :
    F ((m : ℝ) + s) i = m * i + F s i := by
  unfold F
  rw [show (i : ℝ) * (m + s) = (i : ℝ) * s + ((m * i : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg i) hs), Nat.add_comm]

private lemma hit_eq_iff {s : ℝ} (hs : 0 < s) (j i : ℕ) :
    hit s j = i ↔ ceilMul s i ≤ j ∧ j < ceilMul s (i + 1) := by
  change ⌊(j : ℝ) * (1 / s)⌋₊ = i ↔
    ⌈(i : ℝ) * s⌉₊ ≤ j ∧ j < ⌈((i + 1 : ℕ) : ℝ) * s⌉₊
  rw [Nat.floor_eq_iff (by positivity), Nat.ceil_le, Nat.lt_ceil, ← div_eq_mul_one_div,
    le_div_iff₀ hs, div_lt_iff₀ hs, Nat.cast_add, Nat.cast_one]

private lemma ceilMul_step {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (i : ℕ) :
    ceilMul s i ≤ ceilMul s (i + 1) ∧ ceilMul s (i + 1) ≤ ceilMul s i + 1 := by
  constructor
  · apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hs
  · apply Nat.ceil_le.mpr
    push_cast
    have h : (i : ℝ) * s ≤ (ceilMul s i : ℝ) := Nat.le_ceil _
    linarith [add_mul (i : ℝ) 1 s]

private lemma F_complement {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (i : ℕ) :
    F (1 - s) i + ceilMul s i = i := by
  have hC : ceilMul s i ≤ i := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have hFlo : F (1 - s) i = i - ceilMul s i := by
    apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr hs'))).mpr
    rw [Nat.cast_sub hC]
    obtain ⟨hlo, hhi⟩ := ceilMul_bounds hs i
    constructor <;> linarith [mul_sub (i : ℝ) 1 s]
  omega

private lemma hit_ceilMul {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (j : ℕ) :
    ceilMul s (hit s j) = j := by
  obtain ⟨hlo, hhi⟩ := (hit_eq_iff hs j (hit s j)).mp rfl
  have := (ceilMul_step hs.le hs' (hit s j)).2
  omega

private lemma F_freeze_iff_hit {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (i : ℕ) :
    F (1 - s) (i + 1) = F (1 - s) i ↔ ∃ j, hit s j = i := by
  have h₀ := F_complement hs.le hs' i
  have h₁ := F_complement hs.le hs' (i + 1)
  have ⟨_, hC⟩ := ceilMul_step hs.le hs' i
  constructor
  · intro h
    exact ⟨ceilMul s i, (hit_eq_iff hs _ _).mpr ⟨le_rfl, by omega⟩⟩
  · rintro ⟨j, hj⟩
    obtain ⟨hlo, hhi⟩ := (hit_eq_iff hs _ _).mp hj
    omega

private lemma F_gap {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (m i : ℕ) :
    F ((m : ℝ) + s) (i + 1) = F ((m : ℝ) + s) i + m ∨
      F ((m : ℝ) + s) (i + 1) = F ((m : ℝ) + s) i + (m + 1) := by
  simp only [F_add_nat hs, Nat.mul_add, Nat.mul_one]
  rcases F_step hs hs' i with h | h <;> omega

private lemma F_gap_iff_hit {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (m i : ℕ) :
    F ((m : ℝ) + s) (i + 1) = F ((m : ℝ) + s) i + m ↔ ∃ j, hit (1 - s) j = i := by
  rw [← F_freeze_iff_hit (sub_pos.mpr hs') (by linarith : 1 - s ≤ 1), sub_sub_cancel]
  simp only [F_add_nat hs, Nat.mul_add, Nat.mul_one]
  omega

private lemma hit_strictMono {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) : StrictMono (hit s) := by
  apply (F_mono (by positivity : 0 ≤ 1 / s)).strictMono_of_injective
  intro i j h
  change hit s i = hit s j at h
  simpa only [hit_ceilMul hs hs'] using congrArg (ceilMul s) h

/-! The ranks in the merge follow from comparisons of logarithms, as in the
floor formula for the four-power exponents in OEIS A367086. -/

private lemma alpha_pos : 0 < alpha := by linarith [alpha_bounds.1]

private lemma alpha_lt_one : alpha < 1 := by linarith [alpha_bounds.2]

private lemma beta_lt_one : beta < 1 := by linarith [beta_bounds.2]

private lemma one_sub_beta : 1 - beta = alpha := by simp [beta]

private lemma three_pow_strictMono : StrictMono (fun i : ℕ => (3 : ℕ) ^ i) :=
  fun _ _ h => pow_lt_pow_right₀ (by norm_num) h

private lemma four_pow_strictMono : StrictMono (fun j : ℕ => (4 : ℕ) ^ (j + 1)) :=
  fun _ _ h => pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right h 1)

private lemma three_pow_odd (i : ℕ) : Odd ((3 : ℕ) ^ i) := (by decide : Odd (3 : ℕ)).pow

private lemma four_pow_even (j : ℕ) : Even ((4 : ℕ) ^ (j + 1)) := by
  rw [pow_succ]
  exact (by decide : Even (4 : ℕ)).mul_left _

private lemma four_pos_ne_three (i j : ℕ) : (4 : ℕ) ^ (j + 1) ≠ 3 ^ i :=
  fun h => (Nat.not_odd_iff_even.mpr (four_pow_even j)) (h.symm ▸ three_pow_odd i)

private lemma four_le_three_iff (i j : ℕ) : (4 : ℕ) ^ j ≤ 3 ^ i ↔ (j : ℝ) ≤ i * alpha := by
  have hlog := Real.log_le_log_iff (x := (4 : ℝ) ^ j) (y := (3 : ℝ) ^ i)
    (by positivity) (by positivity)
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← hlog, Real.log_pow, Real.log_pow, alpha, ← mul_div_assoc, le_div_iff₀ log4_pos]

private lemma four_lt_three_iff (i j : ℕ) : (4 : ℕ) ^ j < 3 ^ i ↔ (j : ℝ) < i * alpha := by
  have hlog := Real.log_lt_log_iff (x := (4 : ℝ) ^ j) (y := (3 : ℝ) ^ i)
    (by positivity) (by positivity)
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [← hlog, Real.log_pow, Real.log_pow, alpha, ← mul_div_assoc, lt_div_iff₀ log4_pos]

private lemma three_lt_four_iff (i j : ℕ) : (3 : ℕ) ^ i < 4 ^ j ↔ i * alpha < (j : ℝ) := by
  rw [← not_le, four_le_three_iff, not_le]

private lemma four_pos_lt_three_iff (i j : ℕ) : (4 : ℕ) ^ (j + 1) < 3 ^ i ↔ j < F alpha i := by
  calc
    (4 : ℕ) ^ (j + 1) < 3 ^ i ↔ (4 : ℕ) ^ (j + 1) ≤ 3 ^ i :=
      ⟨le_of_lt, fun h => lt_of_le_of_ne h (four_pos_ne_three i j)⟩
    _ ↔ ((j + 1 : ℕ) : ℝ) ≤ i * alpha := four_le_three_iff _ _
    _ ↔ j + 1 ≤ F alpha i :=
      (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg i) alpha_pos.le)).symm
    _ ↔ j < F alpha i := Nat.succ_le_iff

private lemma three_lt_four_pos_iff (i j : ℕ) : (3 : ℕ) ^ i < 4 ^ (j + 1) ↔ F alpha i ≤ j := by
  rw [← not_lt]
  constructor
  · intro h h'
    exact (not_lt_of_ge h.le) ((four_pos_lt_three_iff i j).mpr h')
  · intro h
    exact lt_of_le_of_ne
      (le_of_not_gt (fun h' => h ((four_pos_lt_three_iff i j).mp h')))
      (four_pos_ne_three i j).symm

private lemma three_between_fours (j : ℕ) : ∃ i : ℕ, 4 ^ j < 3 ^ i ∧ 3 ^ i < (4 : ℕ) ^ (j + 1) := by
  have hf := F_bounds (one_div_nonneg.mpr alpha_pos.le) j
  have hlo : (j : ℝ) / alpha < ((F (1 / alpha) j + 1 : ℕ) : ℝ) := by
    rw [div_eq_mul_one_div (j : ℝ) alpha, Nat.cast_add, Nat.cast_one]
    exact hf.2
  have hhi : (F (1 / alpha) j : ℝ) ≤ (j : ℝ) / alpha := by
    rw [div_eq_mul_one_div (j : ℝ) alpha]
    exact hf.1
  refine ⟨F (1 / alpha) j + 1, (four_lt_three_iff _ _).mpr ((div_lt_iff₀ alpha_pos).mp hlo), ?_⟩
  apply (three_lt_four_iff _ _).mpr
  push_cast
  linarith [(le_div_iff₀ alpha_pos).mp hhi, alpha_lt_one,
    add_mul (F (1 / alpha) j : ℝ) 1 alpha]

private lemma earlier_three (i : ℕ) :
    earlier (3 ^ i) = ((Finset.range i).image fun t => (3 : ℕ) ^ t) ∪
      ((Finset.range (F alpha i)).image fun t => (4 : ℕ) ^ (t + 1)) := by
  ext v
  simp only [earlier, Finset.mem_filter, Finset.mem_range, inMerge, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨h, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩
    · exact Or.inl ⟨t, three_pow_strictMono.lt_iff_lt.mp h, rfl⟩
    · cases t with
      | zero =>
        exact Or.inl ⟨0, three_pow_strictMono.lt_iff_lt.mp (by simpa only [pow_zero] using h),
          by simp⟩
      | succ t =>
        exact Or.inr ⟨t, (four_pos_lt_three_iff i t).mp h, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨three_pow_strictMono ht, Or.inl ⟨t, rfl⟩⟩
    · exact ⟨(four_pos_lt_three_iff i t).mpr ht, Or.inr ⟨t + 1, rfl⟩⟩

private noncomputable def rank (i : ℕ) : ℕ := i + F alpha i

private lemma earlier_three_card (i : ℕ) : (earlier (3 ^ i)).card = rank i := by
  rw [earlier_three, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ three_pow_strictMono.injective,
      Finset.card_image_of_injective _ four_pow_strictMono.injective]
    simp [rank]
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro v ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact four_pos_ne_three a b h

private lemma oddAt_iff_rank (k : ℕ) : oddAt k ↔ ∃ i, rank i = k := by
  constructor
  · rintro ⟨v, ⟨i, rfl⟩ | ⟨i, rfl⟩, hk, hodd⟩
    · exact ⟨i, (earlier_three_card i).symm.trans hk⟩
    · cases i with
      | zero => exact ⟨0, (earlier_three_card 0).symm.trans (by simpa using hk)⟩
      | succ i => exact (Nat.not_odd_iff_even.mpr (four_pow_even i) hodd).elim
  · rintro ⟨i, hi⟩
    exact ⟨3 ^ i, Or.inl ⟨i, rfl⟩, (earlier_three_card i).trans hi, three_pow_odd i⟩

private lemma rank_strictMono : StrictMono rank := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h : F alpha i ≤ F alpha (i + 1) := F_mono alpha_pos.le (Nat.le_succ i)
  unfold rank
  omega

private lemma oddPair_iff_rank (k : ℕ) :
    oddPair k ↔ ∃ i, rank i = k ∧ F alpha (i + 1) = F alpha i := by
  unfold oddPair
  rw [oddAt_iff_rank, oddAt_iff_rank]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hij : i < j := rank_strictMono.lt_iff_lt.mp (by omega)
    have hlo : rank i < rank (i + 1) := rank_strictMono (Nat.lt_succ_self i)
    have hhi : rank (i + 1) ≤ rank j := rank_strictMono.monotone (by omega)
    have heq : rank (i + 1) = rank i + 1 := by omega
    refine ⟨i, hi, ?_⟩
    unfold rank at heq
    omega
  · rintro ⟨i, hi, hf⟩
    refine ⟨⟨i, hi⟩, ⟨i + 1, ?_⟩⟩
    unfold rank at hi ⊢
    omega

private lemma F_alpha_at_hit_beta (n : ℕ) : F alpha (hit beta n) + n = hit beta n := by
  simpa only [one_sub_beta, hit_ceilMul beta_pos beta_lt_one.le] using
    F_complement beta_pos.le beta_lt_one.le (hit beta n)

private lemma rank_hit_beta (n : ℕ) : rank (hit beta n) = boundary n := by
  unfold rank boundary
  have := F_alpha_at_hit_beta n
  omega

private lemma oddPair_iff_boundary (k : ℕ) : oddPair k ↔ ∃ n, boundary n = k := by
  rw [oddPair_iff_rank]
  have freeze (i : ℕ) : F alpha (i + 1) = F alpha i ↔ ∃ n, hit beta n = i := by
    simpa only [one_sub_beta] using F_freeze_iff_hit beta_pos beta_lt_one.le i
  simp only [freeze]
  constructor
  · rintro ⟨i, hi, n, rfl⟩
    exact ⟨n, (rank_hit_beta n).symm.trans hi⟩
  · rintro ⟨n, hn⟩
    exact ⟨hit beta n, (rank_hit_beta n).trans hn, n, rfl⟩

private lemma boundary_strictMono : StrictMono boundary := by
  intro i j hij
  rw [← rank_hit_beta, ← rank_hit_beta]
  exact rank_strictMono (hit_strictMono beta_pos beta_lt_one.le hij)

private lemma group_balance (n : ℕ) : groupLen n + 2 * hit beta n + 1 = 2 * hit beta (n + 1) := by
  have h₀ := F_alpha_at_hit_beta n
  have h₁ := F_alpha_at_hit_beta (n + 1)
  have hmono : boundary n ≤ boundary (n + 1) := boundary_strictMono.monotone (Nat.le_succ n)
  unfold groupLen
  unfold boundary at hmono ⊢
  omega

private lemma foursInGroup_card (n : ℕ) :
    (foursInGroup n).card = F alpha (hit beta (n + 1)) - F alpha (hit beta n) := by
  have hF : F alpha (hit beta (n + 1)) ≤ hit beta (n + 1) := by
    have := F_alpha_at_hit_beta (n + 1)
    omega
  rw [← Nat.card_Ico]
  congr 1
  ext j
  simp only [foursInGroup, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
    three_lt_four_pos_iff, four_pos_lt_three_iff]
  omega

private lemma groupLen_eq_card (n : ℕ) : groupLen n = 2 * (foursInGroup n).card + 1 := by
  rw [foursInGroup_card]
  have h₀ := F_alpha_at_hit_beta n
  have h₁ := F_alpha_at_hit_beta (n + 1)
  have h := group_balance n
  omega

private lemma alpha_irrational : Irrational alpha := by
  rintro ⟨q, hq⟩
  have hqpos : (0 : ℚ) < q := by
    exact_mod_cast (show (0 : ℝ) < (q : ℝ) by rw [hq]; exact alpha_pos)
  have hp := Rat.num_pos.mpr hqpos
  have hnum : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hp.le
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have h : (q.num.toNat : ℝ) = (q.den : ℝ) * alpha := by
    rw [hnum, ← hq, Rat.cast_def]
    field_simp
  have hle := (four_le_three_iff q.den q.num.toNat).mpr h.le
  have hge : (3 : ℕ) ^ q.den ≤ 4 ^ q.num.toNat := by
    apply le_of_not_gt
    rw [four_lt_three_iff, h]
    exact lt_irrefl _
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show q.num.toNat ≠ 0 by omega)
  have heq := le_antisymm hle hge
  rw [hj] at heq
  exact four_pos_ne_three q.den j heq

private lemma omega_irrational : Irrational omegaSlope := by
  have hb : Irrational beta := by simpa [beta] using alpha_irrational.natCast_sub 1
  have hc : Irrational c := by simpa [c, one_div] using hb.inv
  have hd : Irrational delta := by simpa [delta] using hc.natCast_sub 5
  have he : Irrational eps := by simpa [eps, one_div] using hd.inv.sub_natCast 5
  have hz : Irrational zeta := by simpa [zeta] using he.natCast_sub 1
  simpa [omegaSlope, one_div] using hz.inv.sub_natCast 2

private lemma F_lt_mul_of_irrational {s : ℝ} (hs : 0 ≤ s) (hirr : Irrational s)
    {i : ℕ} (hi : 0 < i) : (F s i : ℝ) < (i : ℝ) * s := by
  apply lt_of_le_of_ne (F_bounds hs i).1
  intro h
  exact (hirr.natCast_mul hi.ne') ⟨(F s i : ℚ), by simpa using h⟩

private lemma ceilMul_eq_F_add_one {s : ℝ} (hs : 0 ≤ s) (hirr : Irrational s)
    {i : ℕ} (hi : 0 < i) : ceilMul s i = F s i + 1 := by
  have hlo : F s i < ceilMul s i := Nat.lt_ceil.mpr (F_lt_mul_of_irrational hs hirr hi)
  have hhi : ceilMul s i ≤ F s i + 1 := Nat.ceil_le_floor_add_one _
  omega

private lemma F_around_hit_pos {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hirr : Irrational s) (j : ℕ) :
    F s (hit s (j + 1)) = j ∧ F s (hit s (j + 1) + 1) = j + 1 := by
  let i := hit s (j + 1)
  have hi : 0 < i := by
    have h : hit s 0 < hit s (j + 1) := hit_strictMono hs hs' (Nat.zero_lt_succ j)
    simpa [i] using h
  have h₀ : ceilMul s i = j + 1 := hit_ceilMul hs hs' (j + 1)
  have h₁ : j + 1 < ceilMul s (i + 1) := ((hit_eq_iff hs _ _).mp (rfl : hit s (j + 1) = i)).2
  have h₂ := (ceilMul_step hs.le hs' i).2
  have he₀ := ceilMul_eq_F_add_one hs.le hirr hi
  have he₁ : ceilMul s (i + 1) = F s (i + 1) + 1 :=
    ceilMul_eq_F_add_one hs.le hirr (Nat.zero_lt_succ i)
  rw [he₀] at h₀
  rw [he₁] at h₁
  rw [he₁, he₀] at h₂
  change F s i = j ∧ F s (i + 1) = j + 1
  omega

private lemma F_jump_iff_hit_pos {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hirr : Irrational s) (i : ℕ) :
    F s (i + 1) = F s i + 1 ↔ ∃ j, hit s (j + 1) = i := by
  constructor
  · intro h
    refine ⟨F s i, (hit_eq_iff hs _ _).mpr ⟨?_, ?_⟩⟩
    · apply Nat.ceil_le.mpr
      push_cast
      exact (F_bounds hs.le i).2.le
    · apply Nat.lt_ceil.mpr
      rw [← h]
      exact F_lt_mul_of_irrational hs.le hirr (Nat.zero_lt_succ i)
  · rintro ⟨j, rfl⟩
    obtain ⟨h₀, h₁⟩ := F_around_hit_pos hs hs' hirr j
    rw [h₀, h₁]

/-! The smaller gap at each level occurs at a complementary Beatty sequence. -/

private lemma c_frac_bounds : (0 : ℝ) < c - 4 ∧ c - 4 < 1 :=
  ⟨by linarith [c_bounds.1], by linarith [c_bounds.2]⟩

private lemma groupLen_cases (i : ℕ) : groupLen i = 7 ∨ groupLen i = 9 := by
  have h := F_gap c_frac_bounds.1.le c_frac_bounds.2.le 4 i
  rw [Nat.cast_ofNat, show (4 : ℝ) + (c - 4) = c by ring] at h
  change hit beta (i + 1) = hit beta i + 4 ∨ hit beta (i + 1) = hit beta i + 5 at h
  have := group_balance i
  rcases h with h | h <;> omega

private lemma groupLen_short_iff (i : ℕ) : groupLen i = 7 ↔ ∃ j, shortAt j = i := by
  have h := F_gap_iff_hit c_frac_bounds.1.le c_frac_bounds.2 4 i
  rw [Nat.cast_ofNat, show (4 : ℝ) + (c - 4) = c by ring,
    show 1 - (c - 4) = delta by unfold delta; ring] at h
  change (hit beta (i + 1) = hit beta i + 4 ↔ ∃ j, shortAt j = i) at h
  rw [← h]
  have := group_balance i
  omega

private lemma shortAt_strictMono : StrictMono shortAt :=
  hit_strictMono delta_pos (by linarith [delta_bounds.2])

private lemma not_between_adjacent {f : ℕ → ℕ} (hf : StrictMono f) {j i : ℕ}
    (hlo : f j < i) (hhi : i < f (j + 1)) : ¬ ∃ m, f m = i := by
  rintro ⟨m, rfl⟩
  have h₀ := hf.lt_iff_lt.mp hlo
  have h₁ := hf.lt_iff_lt.mp hhi
  omega

private lemma groupLen_between_shorts (j i : ℕ) (hlo : shortAt j < i) (hhi : i < shortAt (j + 1)) :
    groupLen i = 9 :=
  (groupLen_cases i).resolve_left fun h =>
    not_between_adjacent shortAt_strictMono hlo hhi ((groupLen_short_iff i).mp h)

private lemma eps_unit : 0 < eps ∧ eps < 1 :=
  ⟨by linarith [eps_bounds.1], by linarith [eps_bounds.2]⟩

private lemma runLen_cases (i : ℕ) : runLen i = 4 ∨ runLen i = 5 := by
  have h := F_gap eps_unit.1.le eps_unit.2.le 5 i
  rw [Nat.cast_ofNat, show (5 : ℝ) + eps = 1 / delta by unfold eps; ring] at h
  change shortAt (i + 1) = shortAt i + 5 ∨ shortAt (i + 1) = shortAt i + 6 at h
  unfold runLen
  rcases h with h | h <;> omega

private lemma runLen_four_iff (i : ℕ) : runLen i = 4 ↔ ∃ j, fourAt j = i := by
  have h := F_gap_iff_hit eps_unit.1.le eps_unit.2 5 i
  rw [Nat.cast_ofNat, show (5 : ℝ) + eps = 1 / delta by unfold eps; ring, ← zeta] at h
  change (shortAt (i + 1) = shortAt i + 5 ↔ ∃ j, fourAt j = i) at h
  rw [← h]
  unfold runLen
  omega

private lemma runLen_five_iff (i : ℕ) : runLen i = 5 ↔ ¬ ∃ j, fourAt j = i := by
  rw [← runLen_four_iff]
  rcases runLen_cases i with h | h <;> omega

private lemma fourAt_strictMono : StrictMono fourAt :=
  hit_strictMono zeta_pos (by linarith [zeta_bounds.2])

private lemma omega_lt_one : omegaSlope < 1 := by linarith [omega_bounds.2]

private lemma fourAt_formula (i : ℕ) : fourAt i = 2 * i + F omegaSlope i := by
  change F (1 / zeta) i = 2 * i + F omegaSlope i
  rw [show 1 / zeta = 2 + omegaSlope by unfold omegaSlope; ring]
  exact F_add_nat omega_pos.le 2 i

private lemma fourAt_step (i : ℕ) : fourAt (i + 1) = fourAt i + 2 ∨ fourAt (i + 1) = fourAt i + 3 := by
  simp only [fourAt_formula]
  rcases F_step omega_pos.le omega_lt_one.le i with h | h <;> omega

private lemma runLen_four_succ (i : ℕ) (hi : runLen i = 4) : runLen (i + 1) = 5 := by
  obtain ⟨j, rfl⟩ := (runLen_four_iff i).mp hi
  apply (runLen_five_iff _).mpr
  apply not_between_adjacent fourAt_strictMono (Nat.lt_succ_self _)
  rcases fourAt_step j with h | h <;> omega

private lemma exists_between_adjacent {f : ℕ → ℕ} (hf : StrictMono f) (hzero : f 0 = 0) (i : ℕ) :
    ∃ j, f j ≤ i ∧ i < f (j + 1) := by
  induction i with
  | zero =>
    have h : f 0 < f (0 + 1) := hf Nat.zero_lt_one
    exact ⟨0, hzero.le, by simpa only [hzero] using h⟩
  | succ i ih =>
    obtain ⟨j, hlo, hhi⟩ := ih
    by_cases h : i + 1 < f (j + 1)
    · exact ⟨j, by omega, h⟩
    · have he : f (j + 1) = i + 1 := by omega
      have hnext : f (j + 1) < f (j + 1 + 1) := hf (Nat.lt_succ_self _)
      exact ⟨j + 1, he.le, by omega⟩

private lemma fourAt_zero : fourAt 0 = 0 := hit_zero _

private lemma consecutive_fives_iff_gap (i : ℕ) :
    (runLen i = 5 ∧ runLen (i + 1) = 5) ↔
      ∃ j, fourAt (j + 1) = fourAt j + 3 ∧ fourAt j + 1 = i := by
  simp only [runLen_five_iff]
  constructor
  · rintro ⟨h₀, h₁⟩
    obtain ⟨j, hlo, hhi⟩ := exists_between_adjacent fourAt_strictMono fourAt_zero i
    have hne₀ : fourAt j ≠ i := fun h => h₀ ⟨j, h⟩
    have hne₁ : fourAt (j + 1) ≠ i + 1 := fun h => h₁ ⟨j + 1, h⟩
    rcases fourAt_step j with h | h
    · omega
    · exact ⟨j, h, by omega⟩
  · rintro ⟨j, h, rfl⟩
    constructor <;> exact not_between_adjacent fourAt_strictMono (j := j) (by omega) (by omega)

private lemma fourAt_gap_three_iff (i : ℕ) :
    fourAt (i + 1) = fourAt i + 3 ↔ ∃ j, hit omegaSlope (j + 1) = i := by
  rw [← F_jump_iff_hit_pos omega_pos omega_lt_one.le omega_irrational]
  simp only [fourAt_formula]
  omega

private lemma fourAt_at_omega_hit (j : ℕ) : fourAt (hit omegaSlope (j + 1)) + 1 = doubleAt j := by
  rw [fourAt_formula, (F_around_hit_pos omega_pos omega_lt_one.le omega_irrational j).1]
  unfold doubleAt
  omega

private lemma doubleAt_iff (i : ℕ) : (runLen i = 5 ∧ runLen (i + 1) = 5) ↔ ∃ j, doubleAt j = i := by
  rw [consecutive_fives_iff_gap]
  simp only [fourAt_gap_three_iff]
  constructor
  · rintro ⟨m, ⟨j, rfl⟩, h⟩
    exact ⟨j, (fourAt_at_omega_hit j).symm.trans h⟩
  · rintro ⟨j, rfl⟩
    exact ⟨hit omegaSlope (j + 1), ⟨j, rfl⟩, fourAt_at_omega_hit j⟩

private lemma doubleAt_strictMono : StrictMono doubleAt := by
  intro i j hij
  rw [← fourAt_at_omega_hit i, ← fourAt_at_omega_hit j]
  exact Nat.add_lt_add_right (fourAt_strictMono
    (hit_strictMono omega_pos omega_lt_one.le (Nat.add_lt_add_right hij 1))) 1

private lemma doubleGap_balance (j : ℕ) :
    doubleGap j + 2 * hit omegaSlope (j + 1) = 2 * hit omegaSlope (j + 1 + 1) + 1 := by
  have h : doubleAt j ≤ doubleAt (j + 1) := doubleAt_strictMono.monotone (Nat.le_succ j)
  unfold doubleGap
  unfold doubleAt at h ⊢
  omega

private lemma omega_inv_frac : (0 : ℝ) < 1 / omegaSlope - 11 ∧ 1 / omegaSlope - 11 < 1 :=
  ⟨by linarith [omega_inv_bounds.1], by linarith [omega_inv_bounds.2]⟩

private lemma doubleGap_cases (j : ℕ) : doubleGap j = 23 ∨ doubleGap j = 25 := by
  have h := F_gap omega_inv_frac.1.le omega_inv_frac.2.le 11 (j + 1)
  rw [Nat.cast_ofNat, show (11 : ℝ) + (1 / omegaSlope - 11) = 1 / omegaSlope by ring] at h
  change hit omegaSlope (j + 1 + 1) = hit omegaSlope (j + 1) + 11 ∨
    hit omegaSlope (j + 1 + 1) = hit omegaSlope (j + 1) + 12 at h
  have := doubleGap_balance j
  rcases h with h | h <;> omega

private lemma doubleGap_short_iff (j : ℕ) :
    doubleGap j = 23 ↔ ∃ t, hit (12 - 1 / omegaSlope) t = j + 1 := by
  have h := F_gap_iff_hit omega_inv_frac.1.le omega_inv_frac.2 11 (j + 1)
  rw [Nat.cast_ofNat, show (11 : ℝ) + (1 / omegaSlope - 11) = 1 / omegaSlope by ring,
    show 1 - (1 / omegaSlope - 11) = 12 - 1 / omegaSlope by ring] at h
  change (hit omegaSlope (j + 1 + 1) = hit omegaSlope (j + 1) + 11 ↔ _) at h
  rw [← h]
  have := doubleGap_balance j
  omega

private lemma doubleAt_zero : doubleAt 0 = 23 := by
  have h : hit omegaSlope 1 = 11 := by
    change ⌊((1 : ℕ) : ℝ) * (1 / omegaSlope)⌋₊ = 11
    rw [Nat.cast_one, one_mul]
    exact (Nat.floor_eq_iff (one_div_nonneg.mpr omega_pos.le)).mpr
      ⟨by linarith [omega_inv_bounds.1], by linarith [omega_inv_bounds.2]⟩
  norm_num [doubleAt, h]

/-! Counting a complementary Beatty sequence telescopes in the ceiling function. -/

private lemma countValue_succ (w : ℕ → ℕ) (v n : ℕ) :
    countValue w v (n + 1) = countValue w v n + (if w n = v then 1 else 0) := by
  unfold countValue
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : w n = v
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem]
    simp
  · simp [h]

private lemma count_hits {w : ℕ → ℕ} {v offset : ℕ} {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (h : ∀ i, w i = v ↔ ∃ j, hit s j = i + offset) (n : ℕ) :
    countValue w v n + ceilMul s offset = ceilMul s (n + offset) := by
  induction n with
  | zero => simp [countValue]
  | succ n ih =>
    have hstep := ceilMul_step hs.le hs' (n + offset)
    have hiff : w n = v ↔ ceilMul s (n + offset) < ceilMul s (n + offset + 1) := by
      rw [h n]
      simp only [hit_eq_iff hs]
      exact ⟨fun ⟨j, hj, hj'⟩ => hj.trans_lt hj', fun hc => ⟨_, le_rfl, hc⟩⟩
    rw [countValue_succ, show n.succ + offset = n + offset + 1 by omega]
    by_cases hn : w n = v
    · rw [if_pos hn]
      have := hiff.mp hn
      omega
    · rw [if_neg hn]
      have := mt hiff.mpr hn
      omega

private lemma countValue_complement {w : ℕ → ℕ} {lo hi : ℕ} (hne : lo ≠ hi)
    (h : ∀ i, w i = lo ∨ w i = hi) (n : ℕ) :
    countValue w lo n + countValue w hi n = n := by
  have heq : (Finset.range n).filter (fun i => w i = hi) =
      (Finset.range n).filter (fun i => ¬w i = lo) := by
    apply Finset.filter_congr
    intro i _
    exact ⟨fun hhi hlo => hne (hlo.symm.trans hhi), (h i).resolve_left⟩
  unfold countValue
  rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_range]

open Filter

private lemma frequency_of_hit {w : ℕ → ℕ} {v offset : ℕ} {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (h : ∀ i, w i = v ↔ ∃ j, hit s j = i + offset) :
    frequency w v s := by
  have errors (n : ℕ) : (n : ℝ) * s - 1 ≤ (countValue w v n : ℝ) ∧
      (countValue w v n : ℝ) ≤ (n : ℝ) * s + 1 := by
    have hcount : (countValue w v n : ℝ) + (ceilMul s offset : ℝ) =
        (ceilMul s (n + offset) : ℝ) := by exact_mod_cast count_hits hs hs' h n
    obtain ⟨h₀, h₁⟩ := ceilMul_bounds hs.le offset
    obtain ⟨h₂, h₃⟩ := ceilMul_bounds hs.le (n + offset)
    rw [Nat.cast_add, add_mul] at h₂ h₃
    constructor <;> linarith
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => s - (n : ℝ)⁻¹) atTop (nhds s) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hhi : Tendsto (fun n : ℕ => s + (n : ℝ)⁻¹) atTop (nhds s) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  unfold frequency
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn', sub_mul, inv_mul_cancel₀ hn'.ne', mul_comm s]
    exact (errors n).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hn', add_mul, inv_mul_cancel₀ hn'.ne', mul_comm s]
    exact (errors n).2

private lemma frequency_complement {w : ℕ → ℕ} {lo hi : ℕ} {s : ℝ} (hne : lo ≠ hi)
    (h : ∀ i, w i = lo ∨ w i = hi) (hs : frequency w lo s) :
    frequency w hi (1 - s) := by
  unfold frequency at hs ⊢
  have hlim : Tendsto (fun n : ℕ => 1 - (countValue w lo n : ℝ) / n) atTop (nhds (1 - s)) :=
    tendsto_const_nhds.sub hs
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (countValue w lo n : ℝ) + (countValue w hi n : ℝ) = n := by
    exact_mod_cast countValue_complement hne h n
  field_simp [hn']
  linarith

private lemma frequency_pair (w : ℕ → ℕ) (lo hi offset : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hne : lo ≠ hi) (hc : ∀ i, w i = lo ∨ w i = hi)
    (hh : ∀ i, w i = lo ↔ ∃ j, hit s j = i + offset) :
    frequency w lo s ∧ frequency w hi (1 - s) := by
  have h := frequency_of_hit hs hs' hh
  exact ⟨h, frequency_complement hne hc h⟩

end A367083Proof

open A367083Proof OMA.S_oeis_a367083 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367083.main := by
  unfold Statement
  have hshort : shortAt 0 = 0 := hit_zero _
  have hgroup := (groupLen_short_iff 0).mpr ⟨0, hshort⟩
  have hrun := (runLen_four_iff 0).mpr ⟨0, fourAt_zero⟩
  have hfreqGroup := frequency_pair groupLen 7 9 0 delta_pos
    (by linarith [delta_bounds.2]) (by decide) groupLen_cases
    (by simpa only [Nat.add_zero, shortAt] using groupLen_short_iff)
  have hfreqRun := frequency_pair runLen 4 5 0 zeta_pos
    (by linarith [zeta_bounds.2]) (by decide) runLen_cases
    (by simpa only [Nat.add_zero, fourAt] using runLen_four_iff)
  have hfreqDouble := frequency_pair doubleGap 23 25 1
    (by linarith [omega_inv_bounds.2] : 0 < 12 - 1 / omegaSlope)
    (by linarith [omega_inv_bounds.1]) (by decide) doubleGap_cases doubleGap_short_iff
  exact ⟨oddPair_iff_boundary, boundary_strictMono, three_between_fours, groupLen_eq_card,
    groupLen_cases, groupLen_short_iff, shortAt_strictMono, groupLen_between_shorts,
    runLen_cases, runLen_four_iff, fourAt_strictMono, runLen_four_succ, doubleAt_iff,
    doubleAt_strictMono, doubleGap_cases, doubleGap_short_iff,
    ⟨by simp [boundary], hgroup, hshort, hrun, runLen_four_succ 0 hrun, fourAt_zero,
      doubleAt_zero⟩,
    hfreqGroup.1, by simpa only [delta, show 1 - (5 - c) = c - 4 by ring] using hfreqGroup.2,
    hfreqRun.1, by simpa only [zeta, sub_sub_cancel] using hfreqRun.2,
    hfreqDouble.1,
    by simpa only [show 1 - (12 - 1 / omegaSlope) = 1 / omegaSlope - 11 by ring] using hfreqDouble.2⟩
