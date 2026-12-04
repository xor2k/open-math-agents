import OMAStatements.S_mo_339373
import Mathlib

open OMA.S_mo_339373

private lemma mo_freq_pos (k : ℕ) : 0 < frequency k := by
  unfold frequency
  exact div_pos (by exact_mod_cast Nat.factorial_pos k) (by positivity)

private lemma mo_freq_growth (k : ℕ) :
    (k : ℝ) * frequency k ≤ frequency (k + 1) := by
  simp only [frequency, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hf : 0 ≤ (k.factorial : ℝ) := by positivity
  nlinarith
    [mul_nonneg hk hf]

private lemma mo_center (f : ℝ) (hf : 0 < f) (y : ℝ) :
    ∃ c : ℝ, |c - y| ≤ Real.pi / (2 * f) ∧ Real.cos (f * c) = 0 := by
  let m : ℤ := ⌊f * y / Real.pi⌋
  have hl : (m : ℝ) ≤ f * y / Real.pi := Int.floor_le _
  have hu : f * y / Real.pi < (m : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨((m : ℝ) * Real.pi + Real.pi / 2) / f, ?_, ?_⟩
  · have hl' := (le_div_iff₀ Real.pi_pos).mp hl
    have hu' := (div_lt_iff₀ Real.pi_pos).mp hu
    rw [abs_le]
    have hs : f * (Real.pi / (2 * f)) = Real.pi / 2 := by field_simp
    constructor
    · apply (mul_le_mul_iff_right₀ hf).mp
      rw [mul_neg, hs, mul_sub, mul_div_cancel₀ _ (ne_of_gt hf)]
      linarith
    · apply (mul_le_mul_iff_right₀ hf).mp
      rw [hs, mul_sub, mul_div_cancel₀ _ (ne_of_gt hf)]
      linarith
  · rw [mul_div_cancel₀ _ (ne_of_gt hf)]
    rw [add_comm, Real.cos_add_int_mul_pi]
    simp

private lemma mo_nested (c r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hstep : ∀ i, |c (i + 1) - c i| + r (i + 1) ≤ r i) :
    ∃ x : ℝ, ∀ i, |x - c i| ≤ r i := by
  let a := fun i => c i - r i
  let b := fun i => c i + r i
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro i
    dsimp [a]
    linarith [neg_abs_le (c (i + 1) - c i), hstep i]
  have hb : Antitone b := by
    apply antitone_nat_of_succ_le
    intro i
    dsimp [b]
    linarith [le_abs_self (c (i + 1) - c i), hstep i]
  have hab (i j : ℕ) : a i ≤ b j := by
    have hmid (k : ℕ) : a k ≤ b k := by
      dsimp [a, b]
      linarith [hr k]
    rcases le_total i j with hij | hji
    · exact (ha hij).trans (hmid j)
    · exact (hmid i).trans (hb hji)
  refine ⟨sSup (Set.range a), fun i => ?_⟩
  have hlow : a i ≤ sSup (Set.range a) :=
    le_csSup ⟨b 0, fun _ ⟨j, hj⟩ => hj ▸ hab j 0⟩ ⟨i, rfl⟩
  have hupp : sSup (Set.range a) ≤ b i :=
    csSup_le ⟨a 0, ⟨0, rfl⟩⟩ (fun _ ⟨j, hj⟩ => hj ▸ hab j i)
  rw [abs_le]
  dsimp [a, b] at hlow hupp
  constructor <;> linarith

private lemma mo_succ (n : ℕ) (x : ℝ) :
    connesSum (n + 1) x = connesSum n x + Real.sin (frequency n * x) ^ 2 := by
  simp [connesSum, Finset.sum_range_succ]

private lemma mo_zero (x : ℝ) : connesSum 0 x = 0 := by
  simp [connesSum]

private lemma mo_nonneg (n : ℕ) (x : ℝ) : 0 ≤ connesSum n x := by
  unfold connesSum
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma mo_sin_bound (y : ℝ) : Real.sin y ^ 2 ≤ 1 := by
  linarith [Real.sin_sq_add_cos_sq y, sq_nonneg (Real.cos y)]

private lemma mo_upper (n : ℕ) (x : ℝ) :
    connesSum n x ≤ (n : ℝ) - (if 2 ≤ n then 7 / 16 else 0) := by
  have htwo : connesSum 2 x ≤ 2 - 7 / 16 := by
    have hf0 : frequency 0 = 1 := by norm_num [frequency]
    have hf1 : frequency 1 = 1 / 2 := by norm_num [frequency]
    rw [mo_succ 1, mo_succ 0, mo_zero, hf0, hf1, one_mul, zero_add]
    rw [show (1 : ℝ) / 2 * x = x / 2 by ring]
    have hcos := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos
    linarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq (x / 2),
      sq_nonneg (Real.cos x + 1 / 4)]
  by_cases hn : 2 ≤ n
  · rw [if_pos hn]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    subst n
    clear hn
    induction m with
    | zero => simpa using htwo
    | succ m ih =>
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, mo_succ, Nat.cast_succ]
      linarith [mo_sin_bound (frequency (2 + m) * x)]
  · rw [if_neg hn]
    interval_cases n
    · simp [mo_zero]
    · rw [mo_succ 0, mo_zero, zero_add]
      simpa using mo_sin_bound (frequency 0 * x)

private lemma mo_cos_loss (f x c : ℝ) (hf : 0 < f)
    (hc : Real.cos (f * c) = 0) :
    Real.cos (f * x) ^ 2 ≤ (f * |x - c|) ^ 2 := by
  have hcos : |Real.cos (f * x) - Real.cos (f * c)| ≤ |f * x - f * c| := by
    exact Real.abs_cos_sub_cos_le (f * x) (f * c)
  rw [hc, sub_zero, ← mul_sub, abs_mul, abs_of_pos hf] at hcos
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcos 2

private lemma mo_witness :
    ∃ x : ℝ, ∀ i : ℕ, Real.cos (frequency (i + 2) * x) ^ 2 ≤
      (Real.pi ^ 2 / 4) * (1 / ((i : ℝ) + 1) ^ 2) := by
  classical
  let f : ℕ → ℝ := fun i => frequency (i + 2)
  have hf (i : ℕ) : 0 < f i := mo_freq_pos (i + 2)
  let r : ℕ → ℝ := fun i => (Real.pi / (2 * f i)) / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 ≤ r i := by
    have hfi := hf i
    dsimp [r]
    positivity
  have hchoices (i : ℕ) (y : ℝ) :
      ∃ c : ℝ, |c - y| ≤ Real.pi / (2 * f i) ∧ Real.cos (f i * c) = 0 :=
    mo_center (f i) (hf i) y
  choose step hstep using hchoices
  let c : ℕ → ℝ := Nat.rec (step 0 0) (fun i y => step (i + 1) y)
  have hc (i : ℕ) : Real.cos (f i * c i) = 0 := by
    cases i with
    | zero => exact (hstep 0 0).2
    | succ i => exact (hstep (i + 1) (c i)).2
  have hnest (i : ℕ) : |c (i + 1) - c i| + r (i + 1) ≤ r i := by
    have hg : ((i : ℝ) + 2) * f i ≤ f (i + 1) := by
      simpa [f, Nat.cast_add, add_right_comm] using mo_freq_growth (i + 2)
    let A : ℝ := Real.pi / (2 * f i)
    let B : ℝ := Real.pi / (2 * f (i + 1))
    let a : ℝ := (i : ℝ) + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have ha' : 0 < a + 1 := by positivity
    have hfi := hf i
    have hfs := hf (i + 1)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hBA : B * (a + 1) ≤ A := by
      dsimp [A, B, a]
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hh := mul_le_mul_of_nonneg_left hg Real.pi_pos.le
      nlinarith only [hh]
    have hscaled : B / (a + 1) * a ≤ B := by
      calc
        B / (a + 1) * a ≤ B / (a + 1) * (a + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB ha'.le)
        _ = B := div_mul_cancel₀ _ (ne_of_gt ha')
    have hrad : B + B / (a + 1) ≤ A / a := by
      apply (le_div_iff₀ ha).2
      calc
        (B + B / (a + 1)) * a ≤ B * (a + 1) := by
          rw [add_mul, mul_add, mul_one]
          linarith only [hscaled]
        _ ≤ A := hBA
    have hdist : |c (i + 1) - c i| ≤ B := (hstep (i + 1) (c i)).1
    dsimp [r]
    rw [Nat.cast_succ]
    change |c (i + 1) - c i| + B / (a + 1) ≤ A / a
    exact (add_le_add hdist le_rfl).trans hrad
  obtain ⟨x, hx⟩ := mo_nested c r hr hnest
  refine ⟨x, fun i => ?_⟩
  change Real.cos (f i * x) ^ 2 ≤ _
  calc
    Real.cos (f i * x) ^ 2 ≤ (f i * |x - c i|) ^ 2 :=
      mo_cos_loss (f i) x (c i) (hf i) (hc i)
    _ ≤ (f i * r i) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (hf i).le (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hx i) (hf i).le) 2
    _ = _ := by
      dsimp [r]
      have hfi : f i ≠ 0 := ne_of_gt (hf i)
      field_simp [hfi]
      ring

private lemma mo_lower (x : ℝ)
    (hcos : ∀ i : ℕ, Real.cos (frequency (i + 2) * x) ^ 2 ≤
      (Real.pi ^ 2 / 4) * (1 / ((i : ℝ) + 1) ^ 2)) :
    ∀ n : ℕ, (n : ℝ) - (2 + Real.pi ^ 2 / 2) ≤ connesSum n x := by
  let P : ℝ := Real.pi ^ 2 / 4
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hdef (n : ℕ) :
      ((n + 1 : ℕ) : ℝ) - connesSum (n + 1) x =
        (n : ℝ) - connesSum n x + Real.cos (frequency n * x) ^ 2 := by
    rw [Nat.cast_succ, mo_succ]
    linarith [Real.sin_sq_add_cos_sq (frequency n * x)]
  have h (i : ℕ) :
      ((i + 3 : ℕ) : ℝ) - connesSum (i + 3) x ≤
        2 + P * (2 - 1 / ((i : ℝ) + 1)) := by
    induction i with
    | zero =>
      have h0 := hcos 0
      have hh := hdef 2
      norm_num [P] at h0 hh ⊢
      linarith [mo_nonneg 2 x]
    | succ i ih =>
      rw [show i + 1 + 3 = (i + 3) + 1 by omega, hdef]
      have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := Nat.cast_succ i
      rw [hcast]
      have hs := hcos (i + 1)
      rw [show i + 1 + 2 = i + 3 by omega, hcast] at hs
      let a : ℝ := (i : ℝ) + 1
      have ha : 0 < a := by dsimp [a]; positivity
      have htel : 1 / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
        field_simp
        nlinarith
      have htel' := mul_le_mul_of_nonneg_left htel hp
      dsimp [a, P] at htel'
      dsimp [P] at ih
      dsimp [P]
      nlinarith only [ih, hs, htel']
  intro n
  by_cases hn : 3 ≤ n
  · have hn' : n - 3 + 3 = n := by omega
    have hh := h (n - 3)
    rw [hn'] at hh
    have hp' : 0 ≤ P * (1 / (((n - 3 : ℕ) : ℝ) + 1)) := by positivity
    dsimp [P] at hh hp'
    linarith
  · have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    linarith [mo_nonneg n x, sq_nonneg Real.pi]

theorem OMA.solution : type_of% @OMA.S_mo_339373.main := by
  left
  constructor
  · intro n x
    exact ⟨mo_nonneg n x, mo_upper n x⟩
  · obtain ⟨x, hx⟩ := mo_witness
    exact ⟨x, mo_lower x hx⟩
