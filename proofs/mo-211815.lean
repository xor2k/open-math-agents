import OMAStatements.S_mo_211815

open OMA.S_mo_211815

private theorem balance_iff_adjacent {p q : ℝ} {w : ℕ → ℝ} (hpq : p + q = 1) :
    Balance p q w ↔ ∀ n, q * w (n + 1) = p * w n := by
  constructor
  · rintro ⟨hzero, hrec⟩ n
    induction n with
    | zero =>
        linear_combination -hzero - w 0 * hpq
    | succ n ih =>
        linear_combination -hrec n + ih - w (n + 1) * hpq
  · intro h
    constructor
    · linear_combination -(h 0) - w 0 * hpq
    · intro n
      linear_combination h n - h (n + 1) - w (n + 1) * hpq

private theorem balance_geometric {p q : ℝ} (hq : 0 < q) (hpq : p + q = 1)
    {w : ℕ → ℝ} (hw : Balance p q w) (n : ℕ) :
    w n = (p / q) ^ n * w 0 := by
  have hstep (j : ℕ) : w (j + 1) = (p / q) * w j := by
    rw [div_mul_eq_mul_div, eq_div_iff hq.ne']
    exact (mul_comm _ _).trans ((balance_iff_adjacent hpq).mp hw j)
  induction n with
  | zero => simp
  | succ n ih => rw [hstep, ih, pow_succ', mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_211815.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hq hpq w hw n
    exact balance_geometric hq hpq hw n
  · intro p q hq hpq hqp w hw hnonneg hsum
    have hratio : 1 ≤ p / q := (le_div_iff₀ hq).mpr (by simpa using hqp)
    have hlower (n : ℕ) : w 0 ≤ w n := by
      rw [balance_geometric hq hpq hw n]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (one_le_pow₀ hratio (n := n)) (hnonneg 0)
    have hzero : w 0 = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        hsum.summable.tendsto_atTop_zero hlower) (hnonneg 0)
    have hwzero : w = fun _ => 0 := funext fun n => by
      rw [balance_geometric hq hpq hw n, hzero, mul_zero]
    rw [hwzero] at hsum
    exact one_ne_zero (hsum.unique hasSum_zero)
  · intro p q hp hq hpq hpq'
    have hr_nonneg : 0 ≤ p / q := div_nonneg hp hq.le
    have hr_lt : p / q < 1 := (div_lt_iff₀ hq).mpr (by simpa using hpq')
    have hfactor : 0 < 1 - p / q := sub_pos.mpr hr_lt
    refine ⟨fun n => mul_nonneg hfactor.le (pow_nonneg hr_nonneg n), ?_, ?_⟩
    · apply (balance_iff_adjacent hpq).mpr
      intro n
      have hratio : q * (p / q) = p := by field_simp
      calc
        q * ((1 - p / q) * (p / q) ^ (n + 1)) =
            (q * (p / q)) * ((1 - p / q) * (p / q) ^ n) := by rw [pow_succ]; ring
        _ = _ := by rw [hratio]
    · simpa only [mul_inv_cancel₀ hfactor.ne'] using
        (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left (1 - p / q)
  · intro p q hp hq hpq hpq' w hw hsum n
    have hr_nonneg : 0 ≤ p / q := div_nonneg hp hq.le
    have hr_lt : p / q < 1 := (div_lt_iff₀ hq).mpr (by simpa using hpq')
    have hgeom : w = fun j => (p / q) ^ j * w 0 :=
      funext (balance_geometric hq hpq hw)
    rw [hgeom] at hsum
    have hmass := ((hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_right (w 0)).unique hsum
    have hzero : w 0 = 1 - p / q := by
      rw [mul_comm, ← div_eq_mul_inv, div_eq_iff (sub_pos.mpr hr_lt).ne', one_mul] at hmass
      exact hmass
    rw [balance_geometric hq hpq hw n, hzero, mul_comm]
  · intro K hK a hzero hKzero hrec i hi
    have hdiff (j : ℕ) : j < K → a (j + 1) - a j = a 1 - a 0 := by
      induction j with
      | zero =>
          intro _
          rfl
      | succ j ih =>
          intro hj
          linear_combination ih (Nat.lt_of_succ_lt hj) - hrec j hj
    have ha (j : ℕ) : j ≤ K → a j = 1 + (j : ℝ) * (a 1 - a 0) := by
      induction j with
      | zero =>
          intro _
          simpa using hzero
      | succ j ih =>
          intro hj
          have hj' := Nat.lt_of_succ_le hj
          rw [Nat.cast_succ]
          linear_combination hdiff j hj' + ih hj'.le
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have hslope : a 1 - a 0 = -1 / (K : ℝ) := by
      apply (eq_div_iff hKne).mpr
      have h := ha K le_rfl
      rw [hKzero] at h
      linear_combination -h
    rw [ha i hi, hslope]
    ring
