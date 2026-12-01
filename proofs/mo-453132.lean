import OMAStatements.S_mo_453132

/-!
Use binary blocks consisting of a word of fixed weight, one digit set by an
alternating schedule, and a final zero. The zero separates cylinders, and the
largest weight class contains at least $2^k/(k+1)$ words of length $k$.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace OMA.Mo453132

open S_mo_453132

noncomputable section

private def binDigit (b : Bool) : Fin 2 := if b then 1 else 0

private theorem binDigit_injective : Function.Injective binDigit := by
  intro a b h
  cases a <;> cases b <;> simp_all [binDigit]

private def value (a : ℕ → Bool) : ℝ := Real.ofDigits (binDigit ∘ a)

private theorem value_eq (a : ℕ → Bool) : value a = binaryValue a := by
  unfold value Real.ofDigits binaryValue
  congr 1
  funext i
  cases h : a i <;> simp [Real.ofDigitsTerm, binDigit, h, inv_pow]

private theorem value_mem (a : ℕ → Bool) : value a ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private def binPrefix (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * binPrefix a n + (binDigit (a n)).val

private theorem prefix_eq_sum (a : ℕ → Bool) (n : ℕ) :
    (binPrefix a n : ℝ) = 2 ^ n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm (binDigit ∘ a) i := by
  induction n with
  | zero => simp [binPrefix]
  | succ n ih =>
    rw [binPrefix, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih, Finset.sum_range_succ, mul_add,
      Real.ofDigitsTerm]
    simp only [Nat.cast_ofNat]
    have h : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [mul_left_comm _ _ (((2 : ℝ) ^ (n + 1))⁻¹), mul_inv_cancel₀ h, mul_one]
    rw [pow_succ']
    simp only [Function.comp_apply]
    ring

private theorem prefix_eq_iff (a b : ℕ → Bool) (n : ℕ) :
    binPrefix a n = binPrefix b n ↔ ∀ i < n, a i = b i := by
  induction n with
  | zero => simp [binPrefix]
  | succ n ih =>
    have ha := (binDigit (a n)).isLt
    have hb := (binDigit (b n)).isLt
    simp only [binPrefix]
    constructor
    · intro he
      have hlast : (binDigit (a n)).val = (binDigit (b n)).val := by omega
      have hpre : binPrefix a n = binPrefix b n := by omega
      intro i hi
      obtain hi | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact (ih.mp hpre) i hi
      · exact binDigit_injective (Fin.ext hlast)
    · intro h
      rw [ih.mpr (fun i hi => h i (by omega)), h n (Nat.lt_succ_self _)]

private theorem scaled_value (a : ℕ → Bool) (n : ℕ) :
    (2 : ℝ) ^ n * value a = binPrefix a n + value (fun i => a (i + n)) := by
  unfold value
  rw [Real.ofDigits_eq_sum_add_ofDigits _ n, mul_add, ← prefix_eq_sum, ← mul_assoc]
  simp [Function.comp_def]

private theorem dist_value_le {a b : ℕ → Bool} {n : ℕ} (h : ∀ i < n, a i = b i) :
    dist (value a) (value b) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  rw [Real.dist_eq]
  exact Real.abs_ofDigits_sub_ofDigits_le (fun i hi => congrArg binDigit (h i hi))

/-- Different prefixes ending in zero are separated by at least one unit of the binary grid. -/
private theorem inv_pow_le_dist_value {a b : ℕ → Bool} {n : ℕ}
    (ha : a n = false) (hb : b n = false) (hne : ¬ ∀ i < n + 1, a i = b i) :
    ((2 : ℝ) ^ (n + 1))⁻¹ ≤ dist (value a) (value b) := by
  have hn : binPrefix a (n + 1) ≠ binPrefix b (n + 1) := mt (prefix_eq_iff a b _).mp hne
  have hprefix : (2 : ℝ) ≤ |(binPrefix a (n + 1) : ℝ) - binPrefix b (n + 1)| := by
    simp only [binPrefix, ha, hb, binDigit, Bool.false_eq_true, ↓reduceIte, Fin.val_zero,
      Nat.add_zero] at hn ⊢
    have hn' : binPrefix a n ≠ binPrefix b n := by omega
    rcases lt_or_gt_of_ne hn' with h | h
    · have h' : (binPrefix a n : ℝ) + 1 ≤ binPrefix b n := by exact_mod_cast h
      rw [abs_of_nonpos] <;> push_cast <;> linarith
    · have h' : (binPrefix b n : ℝ) + 1 ≤ binPrefix a n := by exact_mod_cast h
      rw [abs_of_nonneg] <;> push_cast <;> linarith
  have htail : |value (fun i => a (i + (n + 1))) - value (fun i => b (i + (n + 1)))| ≤ 1 := by
    have ha' := value_mem (fun i => a (i + (n + 1)))
    have hb' := value_mem (fun i => b (i + (n + 1)))
    simpa only [sub_zero] using abs_sub_le_of_le_of_le ha'.1 ha'.2 hb'.1 hb'.2
  have hs : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  rw [inv_le_iff_one_le_mul₀ hs, Real.dist_eq, mul_comm, ← abs_of_pos hs, ← abs_mul,
    mul_sub, scaled_value, scaled_value]
  have ht := abs_sub (2 ^ (n + 1) * value a - 2 ^ (n + 1) * value b)
    (value (fun i => a (i + (n + 1))) - value (fun i => b (i + (n + 1))))
  rw [scaled_value, scaled_value] at ht
  have he : (binPrefix a (n + 1) : ℝ) + value (fun i => a (i + (n + 1))) -
      (binPrefix b (n + 1) + value (fun i => b (i + (n + 1)))) -
      (value (fun i => a (i + (n + 1))) - value (fun i => b (i + (n + 1)))) =
      binPrefix a (n + 1) - (binPrefix b (n + 1) : ℝ) := by ring
  rw [he] at ht
  linarith

variable {k m : ℕ}

private def blockDigits (w : Fin m → (Fin k → Bool)) (signal : ℕ → Bool)
    (x : ℕ → Fin m) (i : ℕ) : Bool :=
  if h : i % (k + 2) < k then w (x (i / (k + 2))) ⟨_, h⟩
  else if i % (k + 2) = k then signal (i / (k + 2)) else false

private def encode (w : Fin m → (Fin k → Bool)) (signal : ℕ → Bool)
    (x : ℕ → Fin m) : ℝ := value (blockDigits w signal x)

private theorem continuous_encode (w : Fin m → (Fin k → Bool)) (signal : ℕ → Bool) :
    Continuous (encode w signal) := by
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro i
  change Continuous (fun x : ℕ → Fin m => binDigit (blockDigits w signal x i))
  unfold blockDigits
  split
  · exact (continuous_of_discreteTopology (f := fun z : Fin m => binDigit (w z ⟨_, ‹_›⟩))).comp
      (continuous_apply _)
  · exact continuous_const

private theorem blockDigits_index (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool)
    (x : ℕ → Fin m) (n : ℕ) (j : Fin (k + 2)) :
    blockDigits w s x (n * (k + 2) + j) =
      if h : j.val < k then w (x n) ⟨_, h⟩ else if j.val = k then s n else false := by
  have hj := j.isLt
  have hp : 0 < k + 2 := by omega
  have hmod : (n * (k + 2) + j.val) % (k + 2) = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hdiv : (n * (k + 2) + j.val) / (k + 2) = n := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, add_zero]
  simp [blockDigits, hmod, hdiv]

private theorem block_agree_iff {w : Fin m ↪ (Fin k → Bool)} (s : ℕ → Bool)
    (x y : ℕ → Fin m) (n : ℕ) :
    (∀ i < n * (k + 2), blockDigits w s x i = blockDigits w s y i) ↔
      ∀ i < n, x i = y i := by
  constructor
  · intro h i hi
    apply w.injective
    funext j
    have hj := j.isLt
    have hindex : i * (k + 2) + j.val < n * (k + 2) := by
      calc
        _ < (i+1) * (k+2) := by rw [Nat.succ_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    simpa [blockDigits_index w s x i ⟨j, by omega⟩,
      blockDigits_index w s y i ⟨j, by omega⟩, hj] using
      h (i * (k + 2) + (⟨j, by omega⟩ : Fin (k+2))) hindex
  · intro h i hi
    have hdiv : i / (k + 2) < n := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
    simp [blockDigits, h _ hdiv]

private theorem blockDigits_last (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool)
    (x : ℕ → Fin m) (n : ℕ) :
    blockDigits w s x ((n + 1) * (k + 2) - 1) = false := by
  have he : (n+1) * (k+2) - 1 = n * (k+2) + (k+1) := by
    rw [Nat.succ_mul]
    omega
  rw [he]
  simpa using blockDigits_index w s x n ⟨k+1, by omega⟩

private def scale (k n : ℕ) : ℝ := ((2 : ℝ) ^ (n * (k + 2)))⁻¹

private theorem scale_pos (k n : ℕ) : 0 < scale k n := by unfold scale; positivity

private theorem encode_dist_le {w : Fin m ↪ (Fin k → Bool)} (s : ℕ → Bool)
    {x y : ℕ → Fin m} {n : ℕ} (h : ∀ i < n, x i = y i) :
    dist (encode w s x) (encode w s y) ≤ scale k n :=
  dist_value_le ((block_agree_iff s x y n).mpr h)

private theorem encode_dist_ge {w : Fin m ↪ (Fin k → Bool)} (s : ℕ → Bool)
    {x y : ℕ → Fin m} {n : ℕ} (h : ¬ ∀ i < n, x i = y i) :
    scale k n ≤ dist (encode w s x) (encode w s y) := by
  cases n with
  | zero => exact (h (by simp)).elim
  | succ n =>
    have he : (n + 1) * (k + 2) - 1 + 1 = (n+1) * (k+2) := by
      have hp : 0 < (n+1) * (k+2) := by positivity
      omega
    unfold scale encode
    rw [← he]
    exact inv_pow_le_dist_value (blockDigits_last w s x n) (blockDigits_last w s y n)
      (by rw [he]; exact mt (block_agree_iff s x y _).mp h)

private def weight (w : Fin k → Bool) : ℕ := ∑ j : Fin k, if w j then 1 else 0

private theorem weight_le (w : Fin k → Bool) : weight w ≤ k := by
  calc
    _ ≤ ∑ j : Fin k, (1 : ℕ) := Finset.sum_le_sum fun j _ => by split <;> omega
    _ = k := by simp

private theorem exists_words (k : ℕ) :
    ∃ (m : ℕ) (w : Fin m ↪ (Fin k → Bool)) (b : ℕ),
      (∀ j, weight (w j) = b) ∧ m ≤ 2 ^ k ∧ 2 ^ k ≤ (k + 1) * m := by
  classical
  let f (w : Fin k → Bool) : Fin (k + 1) := ⟨weight w, Nat.lt_succ_of_le (weight_le _)⟩
  let fiber (j : Fin (k + 1)) : Finset (Fin k → Bool) := Finset.univ.filter (fun w => f w = j)
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1)))
    (fun j => (fiber j).card) Finset.univ_nonempty
  have hc : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp
  let w : Fin (fiber b).card ↪ (Fin k → Bool) :=
    (fiber b).equivFin.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨(fiber b).card, w, b.val, ?_, ?_, ?_⟩
  · intro j
    have hj := ((fiber b).equivFin.symm j).property
    exact congrArg Fin.val (Finset.mem_filter.mp hj).2
  · rw [← hc, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  · calc
      2 ^ k = ∑ j : Fin (k + 1), (fiber j).card := by
        rw [← hc, ← Finset.card_univ]
        exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _j : Fin (k + 1), (fiber b).card := Finset.sum_le_sum hb
      _ = _ := by simp

/-- On each pair of successive intervals the endpoints witness different densities. -/
private def alternating (n : ℕ) : Bool := by
  classical
  exact decide (∃ j : ℕ, 16 ^ j ≤ n ∧ n < 4 * 16 ^ j)

private theorem alternating_true {n j : ℕ} (h₁ : 16 ^ j ≤ n) (h₂ : n < 4 * 16 ^ j) :
    alternating n = true := by
  simp [alternating, show ∃ l : ℕ, 16 ^ l ≤ n ∧ n < 4 * 16 ^ l from ⟨j, h₁, h₂⟩]

private theorem alternating_false {n j : ℕ} (h₁ : 4 * 16 ^ j ≤ n) (h₂ : n < 16 ^ (j + 1)) :
    alternating n = false := by
  simp only [alternating, decide_eq_false_iff_not]
  rintro ⟨l, hl₁, hl₂⟩
  rcases le_or_gt l j with h | h
  · have := Nat.pow_le_pow_right (by decide : 0 < 16) h
    omega
  · exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 16) h)) (hl₁.trans_lt h₂)

private def score (b : Bool) : ℝ := if b then 1 else 0

private theorem score_nonneg (b : Bool) : 0 ≤ score b := by cases b <;> norm_num [score]
private theorem score_le_one (b : Bool) : score b ≤ 1 := by cases b <;> norm_num [score]

private theorem alternating_high (j : ℕ) :
    (3 : ℝ) * (16 : ℕ)^j ≤ ∑ i ∈ Finset.range (4 * 16 ^ j), score (alternating i) := by
  have he : 4 * (16 : ℕ)^j = 16^j + 3 * 16^j := by omega
  rw [he, Finset.sum_range_add]
  have h : (∑ i ∈ Finset.range (3 * 16 ^ j), score (alternating (16 ^ j + i))) =
      (3 * (16 : ℕ)^j : ℕ) := by
    trans ∑ _i ∈ Finset.range (3 * 16 ^ j), (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [alternating_true (j := j) (by omega) (by omega)]
      rfl
    · simp
  rw [h]
  push_cast
  linarith [Finset.sum_nonneg (s := Finset.range (16^j))
    (fun i _ => score_nonneg (alternating i))]

private theorem alternating_low (j : ℕ) :
    (∑ i ∈ Finset.range (16 ^ (j + 1)), score (alternating i)) ≤
      (4 : ℝ) * (16 : ℕ)^j := by
  have he : (16 : ℕ)^(j+1) = 4 * 16^j + 12 * 16^j := by rw [pow_succ]; omega
  rw [he, Finset.sum_range_add]
  have h : (∑ i ∈ Finset.range (12 * 16 ^ j), score (alternating (4 * 16 ^ j + i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [alternating_false (j := j) (by omega) (by omega)]
    rfl
  rw [h, add_zero]
  calc
    _ ≤ ∑ _i ∈ Finset.range (4 * 16 ^ j), (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => score_le_one (alternating i)
    _ = _ := by simp

private theorem score_block (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool)
    (x : ℕ → Fin m) (n : ℕ) :
    (∑ j ∈ Finset.range (k + 2), score (blockDigits w s x (n * (k + 2) + j))) =
      (weight (w (x n)) : ℝ) + score (s n) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hi (j : Fin (k+2)) :
      score (blockDigits w s x (n * (k+2) + (j : ℕ))) =
        score (if h : j.val < k then w (x n) ⟨_, h⟩ else if j.val = k then s n else false) :=
    congrArg score (blockDigits_index w s x n j)
  simp_rw [hi]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.not_lt_of_ge (Nat.le_succ k),
    Nat.succ_ne_self, ↓reduceDIte, ↓reduceIte, score, Bool.false_eq_true, add_zero, lt_self_iff_false]
  unfold weight
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [j.isLt]


private theorem score_blocks (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool)
    (x : ℕ → Fin m) {b : ℕ} (hb : ∀ j, weight (w j) = b) (n : ℕ) :
    (∑ i ∈ Finset.range (n * (k + 2)), score (blockDigits w s x i)) =
      (n : ℝ) * b + ∑ i ∈ Finset.range n, score (s i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, score_block, hb, Finset.sum_range_succ]
    push_cast
    ring

private theorem freq_bounds (a : ℕ → Bool) (n : ℕ) :
    0 ≤ digitFreq a n ∧ digitFreq a n ≤ 1 := by
  change 0 ≤ (∑ i ∈ Finset.range n, score (a i)) / (n : ℝ) ∧
    (∑ i ∈ Finset.range n, score (a i)) / (n : ℝ) ≤ 1
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => score_nonneg (a i)) (by positivity), ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => score_le_one (a i)
      _ = _ := by simp

private theorem freq_at_blocks (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool)
    (x : ℕ → Fin m) {b : ℕ} (hb : ∀ j, weight (w j) = b) {n : ℕ} (hn : 0 < n) :
    digitFreq (blockDigits w s x) (n * (k + 2)) =
      ((b : ℝ) + (∑ i ∈ Finset.range n, score (s i)) / n) / (k + 2) := by
  change (∑ i ∈ Finset.range (n * (k + 2)), score (blockDigits w s x i)) / _ = _
  rw [score_blocks w s x hb]
  push_cast
  field_simp

private theorem encode_mem_bad (w : Fin m → (Fin k → Bool)) {b : ℕ}
    (hb : ∀ j, weight (w j) = b) (x : ℕ → Fin m) :
    encode w alternating x ∈ nonConvergentDigitSet := by
  let a := blockDigits w alternating x
  refine ⟨a, value_eq a, ?_⟩
  have hlo : ∃ᶠ n in atTop, digitFreq a n ≤ ((b : ℝ) + 1/4) / (k + 2) := by
    apply frequently_atTop.2
    intro N
    let n : ℕ := 16 ^ (N + 1)
    have hN : N ≤ n := (Nat.lt_pow_self (n := N+1) (by decide : 1 < 16)).le.trans' (by omega)
    have hn : 0 < n := by dsimp [n]; positivity
    refine ⟨n * (k+2), hN.trans (Nat.le_mul_of_pos_right _ (by omega)), ?_⟩
    rw [freq_at_blocks w alternating x hb hn]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add_right
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    have hl := alternating_low N
    change _ ≤ (1 / 4 : ℝ) * ((16 ^ (N+1) : ℕ) : ℝ)
    push_cast at hl ⊢
    rw [pow_succ]
    linarith
  have hhi : ∃ᶠ n in atTop, ((b : ℝ) + 3/4) / (k + 2) ≤ digitFreq a n := by
    apply frequently_atTop.2
    intro N
    let n : ℕ := 4 * 16 ^ N
    have hN : N ≤ n := (Nat.lt_pow_self (n := N) (by decide : 1 < 16)).le.trans (by dsimp [n]; omega)
    have hn : 0 < n := by dsimp [n]; positivity
    refine ⟨n * (k+2), hN.trans (Nat.le_mul_of_pos_right _ (by omega)), ?_⟩
    rw [freq_at_blocks w alternating x hb hn]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add_right
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    have hh := alternating_high N
    change (3 / 4 : ℝ) * ((4 * 16 ^ N : ℕ) : ℝ) ≤ _
    push_cast at hh ⊢
    linarith
  have h₁ : atTop.IsBoundedUnder (· ≥ ·) (digitFreq a) :=
    isBoundedUnder_of_eventually_ge (Filter.Eventually.of_forall fun n => (freq_bounds a n).1)
  have h₂ : atTop.IsBoundedUnder (· ≤ ·) (digitFreq a) :=
    isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall fun n => (freq_bounds a n).2)
  refine (liminf_le_of_frequently_le hlo h₁).trans_lt
    (lt_of_lt_of_le ?_ (le_limsup_of_frequently_le hhi h₂))
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

private def base (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 2)

private theorem base_gt_one (k : ℕ) : 1 < base k := by
  exact one_lt_pow₀ (by norm_num) (by omega)

private theorem scale_eq_pow (k n : ℕ) : scale k n = (base k)⁻¹ ^ n := by
  rw [scale, base, Nat.mul_comm, pow_mul, inv_pow]

private theorem scale_bracket (k : ℕ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ n, scale k (n + 1) < r ∧ r ≤ scale k n := by
  have he : ∃ n, scale k n < r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr.1 (inv_lt_one_of_one_lt₀ (base_gt_one k))
    exact ⟨n, by rwa [scale_eq_pow]⟩
  have hn := Nat.find_spec he
  cases hN : Nat.find he with
  | zero =>
    rw [hN, scale_eq_pow, pow_zero] at hn
    exact (hn.not_ge hr.2).elim
  | succ n =>
    exact ⟨n, hN ▸ hn, not_lt.mp (Nat.find_min he (by omega))⟩

private def exponent (k m : ℕ) := Real.logb (base k) (m : ℝ)

private theorem scale_rpow (hm : 0 < m) (k n : ℕ) :
    scale k n ^ exponent k m = (m : ℝ)⁻¹ ^ n := by
  have hb : 0 < base k := (base_gt_one k).trans' zero_lt_one
  have h : base k ^ exponent k m = (m : ℝ) :=
    Real.rpow_logb hb (base_gt_one k).ne' (by exact_mod_cast hm)
  rw [scale_eq_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
    Real.rpow_mul (by positivity), Real.inv_rpow hb.le, h, Real.rpow_natCast]

private def wordLaw (m : ℕ) : Measure (Fin m) :=
  ProbabilityTheory.uniformOn univ

private def productLaw (m : ℕ) : Measure (ℕ → Fin m) :=
  Measure.infinitePi (fun _ : ℕ => wordLaw m)

private instance [Nonempty (Fin m)] : IsProbabilityMeasure (wordLaw m) := by
  unfold wordLaw
  infer_instance

private instance [Nonempty (Fin m)] : IsProbabilityMeasure (productLaw m) := by
  unfold productLaw
  infer_instance

private def cylinder (x : ℕ → Fin m) (n : ℕ) : Set (ℕ → Fin m) :=
  {y | ∀ i < n, y i = x i}

private theorem cylinder_measure [Nonempty (Fin m)] (x : ℕ → Fin m) (n : ℕ) :
    productLaw m (cylinder x n) = (m : ℝ≥0∞)⁻¹ ^ n := by
  have he : cylinder x n = (↑(Finset.range n) : Set ℕ).pi (fun i => {x i}) := by
    ext y
    simp [cylinder, Set.mem_pi]
  rw [he, productLaw, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (x i))]
  simp [wordLaw, ProbabilityTheory.uniformOn_univ]

private def blockMeasure (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool) : Measure ℝ :=
  (productLaw m).map (encode w s)

private instance [Nonempty (Fin m)] (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool) :
    IsProbabilityMeasure (blockMeasure w s) :=
  Measure.isProbabilityMeasure_map (continuous_encode w s).measurable.aemeasurable

private theorem encode_range_closed (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool) :
    IsClosed (range (encode w s)) :=
  (isCompact_range (continuous_encode w s)).isClosed

private theorem blockMeasure_compl (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool) :
    blockMeasure w s (range (encode w s))ᶜ = 0 := by
  rw [blockMeasure, Measure.map_apply (continuous_encode w s).measurable
    (encode_range_closed w s).measurableSet.compl]
  have : encode w s ⁻¹' (range (encode w s))ᶜ = ∅ := by
    ext x
    simp
  rw [this, measure_empty]

private theorem blockMeasure_support (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool) :
    (blockMeasure w s).support ⊆ range (encode w s) :=
  Measure.support_subset_of_isClosed (encode_range_closed w s) (mem_ae_iff.mpr (blockMeasure_compl w s))

private theorem blockMeasure_range [Nonempty (Fin m)] (w : Fin m → (Fin k → Bool)) (s : ℕ → Bool) :
    blockMeasure w s (range (encode w s)) = 1 := by
  rw [blockMeasure, Measure.map_apply (continuous_encode w s).measurable
    (encode_range_closed w s).measurableSet]
  simp

/-- An open ball lies between the cylinders at two successive levels. -/
private theorem blockMeasure_ball [Nonempty (Fin m)] {w : Fin m ↪ (Fin k → Bool)} (s : ℕ → Bool)
    (hm : 1 < m) (x : ℕ → Fin m) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ENNReal.ofReal ((m : ℝ)⁻¹ * r ^ exponent k m) ≤ blockMeasure w s (Metric.ball (encode w s x) r) ∧
    blockMeasure w s (Metric.ball (encode w s x) r) ≤ ENNReal.ofReal ((m : ℝ) * r ^ exponent k m) := by
  obtain ⟨n, hlo, hhi⟩ := scale_bracket k hr
  have hα : 0 < exponent k m := Real.logb_pos (base_gt_one k) (by exact_mod_cast hm)
  have hc : 0 < (m : ℝ) := by positivity
  have hpow (j : ℕ) :
      productLaw m (cylinder x j) = ENNReal.ofReal ((m : ℝ)⁻¹ ^ j) := by
    rw [cylinder_measure, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hc]
    simp
  have hl : cylinder x (n + 1) ⊆ encode w s ⁻¹' Metric.ball (encode w s x) r := by
    intro y hy
    exact (encode_dist_le s hy).trans_lt hlo
  have hu : encode w s ⁻¹' Metric.ball (encode w s x) r ⊆ cylinder x n := by
    intro y hy
    by_contra hn
    exact ((encode_dist_ge s hn).trans_lt (Metric.mem_ball.mp hy)).not_ge hhi
  simp only [blockMeasure, Measure.map_apply (continuous_encode w s).measurable Metric.isOpen_ball.measurableSet]
  constructor
  · refine (ENNReal.ofReal_le_ofReal ?_).trans ((hpow (n+1)).symm.trans_le (measure_mono hl))
    rw [pow_succ', ← scale_rpow (Nat.zero_lt_of_lt hm)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1.le hhi hα.le) (by positivity)
  · refine (measure_mono hu).trans ((hpow n).trans_le (ENNReal.ofReal_le_ofReal ?_))
    have he : (m : ℝ) * ((m : ℝ)⁻¹ ^ (n + 1)) = (m : ℝ)⁻¹ ^ n := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [← he, ← scale_rpow (Nat.zero_lt_of_lt hm)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (scale_pos k _).le hlo.le hα.le) hc.le

private theorem blockMeasure_regular [Nonempty (Fin m)] (w : Fin m ↪ (Fin k → Bool))
    (s : ℕ → Bool) (hm : 1 < m) : IsAhlforsRegular (exponent k m) (blockMeasure w s) := by
  have hc : 0 < (m : ℝ) := by positivity
  refine ⟨(m : ℝ)⁻¹, m, inv_pos.mpr hc, hc, ?_⟩
  intro z hz r hr
  obtain ⟨x, rfl⟩ := blockMeasure_support w s hz
  exact blockMeasure_ball s hm x hr

/-- The upper ball estimate controls the mass of all sets of small diameter. -/
private theorem dim_bound {μ : Measure ℝ} {S X : Set ℝ} {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hS : μ Sᶜ = 0) (hX : 0 < μ X)
    (hball : ∀ x ∈ S, ∀ r ∈ Ioc (0 : ℝ) 1,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ α)) :
    ENNReal.ofReal α ≤ dimH X := by
  let c := ENNReal.ofReal C
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hmass : c⁻¹ • μ ≤ μH[α] := by
    apply Measure.le_hausdorffMeasure α _ (ENNReal.ofReal (1/2)) (by norm_num)
    intro t ht
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hc hct]
    by_cases h : (t ∩ S).Nonempty
    · obtain ⟨x, hxt, hxS⟩ := h
      let d := (Metric.ediam t).toReal
      have hfin : Metric.ediam t ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
      have hd : 0 ≤ d := ENNReal.toReal_nonneg
      have hd' : d < 1 :=
        (ENNReal.toReal_le_of_le_ofReal (by norm_num) ht).trans_lt (by norm_num)
      have hd_eq : ENNReal.ofReal d = Metric.ediam t := ENNReal.ofReal_toReal hfin
      rw [← hd_eq, ENNReal.ofReal_rpow_of_nonneg hd hα.le, ← ENNReal.ofReal_mul hC.le]
      have hcont : Continuous fun r : ℝ => ENNReal.ofReal (C * r ^ α) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hα.le))
      let : (𝓝[>] d).NeBot := nhdsGT_neBot d
      apply ge_of_tendsto (x := 𝓝[>] d) (hcont.continuousAt.mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioc_mem_nhdsGT hd'] with r hr
      have hsub : t ⊆ Metric.ball x r := by
        intro y hyt
        have hdist : dist y x ≤ d := by
          have he := ENNReal.toReal_mono hfin (Metric.edist_le_ediam_of_mem hyt hxt)
          rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at he
        exact hdist.trans_lt hr.1
      exact (measure_mono hsub).trans (hball x hxS r ⟨hd.trans_lt hr.1, hr.2⟩)
    · have hsub : t ⊆ Sᶜ := fun x hx hxS => h ⟨x, hx, hxS⟩
      simp [measure_mono_null hsub hS]
  have hpos : 0 < (c⁻¹ • μ) X := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr hct) hX.ne')
  let d : ℝ≥0 := ⟨α, hα.le⟩
  have hdim : (d : ℝ≥0∞) ≤ dimH X :=
    le_dimH_of_hausdorffMeasure_ne_zero (hpos.trans_le (hmass X)).ne'
  have he : ENNReal.ofReal (d : ℝ) = (d : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  rw [← he] at hdim
  exact hdim

/-- A largest weight class loses at most a factor of (k+1) among the (2^k) words. -/
private theorem exists_large_words (β : ℝ) (hβ : β < 1) :
    ∃ (k m : ℕ) (w : Fin m ↪ (Fin k → Bool)) (b : ℕ),
      (∀ j, weight (w j) = b) ∧ m ≤ 2 ^ k ∧ base k ^ β < (m : ℝ) := by
  let ρ := (2 : ℝ) ^ (β - 1)
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlim : Tendsto (fun k : ℕ => (2 : ℝ) ^ (2 * β) * (((k : ℝ) + 1) * ρ ^ k))
      atTop (𝓝 0) := by
    simpa only [add_mul, one_mul, add_zero, mul_zero] using
      ((tendsto_self_mul_const_pow_of_lt_one hρ₀ hρ).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ)).const_mul ((2 : ℝ) ^ (2 * β))
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨m, w, b, hb, hm, hcount⟩ := exists_words k
  have he : base k ^ β / (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * β) * ρ ^ k := by
    calc
      _ = (2 : ℝ) ^ (((k : ℝ) + 2) * β - k) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, base, ← Real.rpow_natCast_mul (by norm_num)]
        push_cast
        norm_num
      _ = _ := by
        rw [show ((k : ℝ) + 2) * β - k = 2 * β + (β - 1) * k by ring,
          Real.rpow_add (by norm_num),
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (β - 1) (k : ℝ), Real.rpow_natCast]
  have hgrowth : ((k : ℝ) + 1) * base k ^ β < (2 : ℝ) ^ k := by
    apply (div_lt_one (by positivity)).mp
    rw [mul_div_assoc, he]
    convert hk using 1
    ring
  have hcount' : (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * m := by exact_mod_cast hcount
  exact ⟨k, m, w, b, hb, hm, lt_of_mul_lt_mul_left (hgrowth.trans_le hcount') (by positivity)⟩

private theorem regular_measures (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ α : ℝ, β < α ∧ α < 1 ∧ ENNReal.ofReal α ≤ dimH nonConvergentDigitSet ∧
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.support ⊆ Icc (0 : ℝ) 1 ∧
        IsAhlforsRegular α μ ∧ 0 < μ nonConvergentDigitSet := by
  obtain ⟨k, m, w, b, hb, hm, hlarge⟩ := exists_large_words β hβ₁
  have hbase := base_gt_one k
  have hm' : 1 < m := by
    exact_mod_cast (Real.one_lt_rpow hbase hβ₀).trans hlarge
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let α := exponent k m
  have hα₀ : β < α := (Real.lt_logb_iff_rpow_lt hbase (by positivity)).mpr hlarge
  have hα₁ : α < 1 := by
    apply (Real.logb_lt_iff_lt_rpow hbase (by positivity)).mpr
    rw [Real.rpow_one, base, pow_add]
    exact (by exact_mod_cast hm : (m : ℝ) ≤ (2 : ℝ) ^ k).trans_lt
      (lt_mul_of_one_lt_right (by positivity) (by norm_num))
  let μ := blockMeasure w alternating
  let S := range (encode w alternating)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hS : S ⊆ nonConvergentDigitSet := by
    rintro _ ⟨x, rfl⟩
    exact encode_mem_bad w hb x
  have hX : 0 < μ nonConvergentDigitSet :=
    (show (0 : ℝ≥0∞) < 1 by simp).trans_le ((blockMeasure_range w alternating).symm.trans_le (measure_mono hS))
  have hsupp : μ.support ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨y, rfl⟩ := blockMeasure_support w alternating hx
    exact value_mem (blockDigits w alternating y)
  have hdim : ENNReal.ofReal α ≤ dimH nonConvergentDigitSet := by
    apply dim_bound (hβ₀.trans hα₀) (show (0 : ℝ) < m by positivity)
      (blockMeasure_compl w alternating) hX
    rintro _ ⟨x, rfl⟩ r hr
    exact (blockMeasure_ball alternating hm' x hr).2
  exact ⟨α, hα₀, hα₁, hdim, μ, hprob, hsupp, blockMeasure_regular w alternating hm', hX⟩

private theorem result : type_of% @OMA.S_mo_453132.main := by
  constructor
  · obtain ⟨α, hα, hα', -, hμ⟩ := regular_measures (1/2) (by norm_num) (by norm_num)
    exact ⟨α, (by norm_num : (0 : ℝ) < 1/2).trans hα, hα', hμ⟩
  · refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
    by_contra! h
    obtain ⟨β, hβ, hβ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hβ₀ : 0 < (β : ℝ) := by
      exact_mod_cast (ENNReal.coe_pos.mp (zero_le.trans_lt hβ))
    have hβ₁ : (β : ℝ) < 1 := by exact_mod_cast hβ'
    obtain ⟨α, hα, -, hdim, -⟩ := regular_measures β hβ₀ hβ₁
    apply hβ.not_ge
    simpa only [ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_le_ofReal hα.le).trans hdim

end

end OMA.Mo453132

theorem OMA.solution : type_of% @OMA.S_mo_453132.main := OMA.Mo453132.result
