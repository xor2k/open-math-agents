import OMAStatements.S_mo_434445
import Mathlib

namespace OMA.P_mo_434445

open Finset OMA.S_mo_434445

/-- the character value plus one, by Euler's criterion, at the prime 8089 -/
def code (n : ℕ) : ℕ :=
  if n % 8089 = 0 then 1 else if n ^ 4044 % 8089 = 1 then 2 else 0

/-- running sum of the codes -/
def T : ℕ → ℕ
  | 0 => 0
  | n + 1 => T n + code (n + 1)

/-- checks that the shifted partial sums stay in a window and return to the start -/
def ok : ℕ → ℕ → ℕ → Bool
  | 0, n, s => s == 60 + n
  | k + 1, n, s => 9 + n ≤ s && (s ≤ 111 + n && ok k (n + 1) (s + code (n + 1)))

/-- scaled lower sum, positive part -/
def fA : ℕ → ℕ
  | 0 => 0
  | n + 1 => fA n + (if code (n + 1) = 2 then 1000000000 / (n + 1) else 0)

/-- scaled lower sum, negative part -/
def fB : ℕ → ℕ
  | 0 => 0
  | n + 1 => fB n + (if code (n + 1) = 2 then 0 else 1000000000 / (n + 1) + 1)

lemma ok_spec : ∀ k n s, ok k n s = true →
    (∀ j < k, 9 + (n + j) + T n ≤ s + T (n + j) ∧ s + T (n + j) ≤ 111 + (n + j) + T n) ∧
      s + T (n + k) = 60 + (n + k) + T n := by
  intro k
  induction k with
  | zero =>
    intro n s h
    simp only [ok, beq_iff_eq] at h
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    simp only [Nat.add_zero]
    omega
  | succ k ih =>
    intro n s h
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := ih (n + 1) (s + code (n + 1)) h3
    have hT : T (n + 1) = T n + code (n + 1) := rfl
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases j with _ | j
      · simp only [Nat.add_zero]
        omega
      · have := i1 j (by omega)
        rw [show n + 1 + j = n + (j + 1) by omega] at this
        omega
    · rw [show n + 1 + k = n + (k + 1) by omega] at i2
      omega

lemma ok_true : ok 8089 0 60 = true := by decide +kernel

lemma fAB : fB 8089 + 3962000000 ≤ fA 8089 := by decide +kernel

instance fp : Fact (Nat.Prime 8089) := ⟨by norm_num⟩

lemma chi_eq (n : ℕ) : chi 8089 n = (code n : ℤ) - 1 := by
  have h1 : chi 8089 n = legendreSym 8089 (n : ℤ) := by
    unfold chi
    rw [if_pos (by norm_num), jacobiSym.legendreSym.to_jacobiSym]
  rw [h1]
  unfold code
  by_cases h0 : n % 8089 = 0
  · rw [if_pos h0]
    have : ((n : ℤ) : ZMod 8089) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h0
    rw [(legendreSym.eq_zero_iff 8089 (n : ℤ)).mpr this]
    norm_num
  · rw [if_neg h0]
    have hne : ((n : ℤ) : ZMod 8089) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => h0 (Nat.mod_eq_zero_of_dvd h)
    have hne' : (n : ZMod 8089) ≠ 0 := by simpa using hne
    have key : (n ^ 4044 % 8089 = 1) ↔ ((n : ZMod 8089) ^ (8089 / 2) = 1) := by
      rw [show (8089 / 2 : ℕ) = 4044 by norm_num]
      have e : ((n : ZMod 8089) ^ 4044 = 1) ↔ (((n ^ 4044 : ℕ) : ZMod 8089) = ((1 : ℕ) : ZMod 8089)) := by
        push_cast
        rfl
      rw [e, ZMod.natCast_eq_natCast_iff']
    by_cases h2 : n ^ 4044 % 8089 = 1
    · rw [if_pos h2]
      have sq : IsSquare (n : ZMod 8089) := (ZMod.euler_criterion 8089 hne').mpr (key.mp h2)
      have : legendreSym 8089 (n : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff 8089 hne]
        simpa using sq
      rw [this]
      norm_num
    · rw [if_neg h2]
      have nsq : ¬ IsSquare (n : ZMod 8089) := fun sq =>
        h2 (key.mpr ((ZMod.euler_criterion 8089 hne').mp sq))
      have : legendreSym 8089 (n : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff 8089]
        simpa using nsq
      rw [this]
      norm_num

lemma code_add (n : ℕ) : code (n + 8089) = code n := by
  unfold code
  rw [Nat.add_mod_right, Nat.pow_mod (n + 8089), Nat.add_mod_right, ← Nat.pow_mod]

/-- partial sums of the character -/
noncomputable def Sm (N : ℕ) : ℝ := ∑ j ∈ range N, (chi 8089 (j + 1) : ℝ)

/-- partial sums of the series -/
noncomputable def Pm (N : ℕ) : ℝ := ∑ j ∈ range N, (chi 8089 (j + 1) : ℝ) / ((j : ℝ) + 1)

lemma T_succ (m : ℕ) : T (m + 1) = T m + code (m + 1) := rfl

lemma T_zero : T 0 = 0 := rfl

lemma Sm_eq (N : ℕ) : Sm N = (T N : ℝ) - N := by
  induction N with
  | zero => simp [Sm, T]
  | succ N ih =>
    have : Sm (N + 1) = Sm N + (chi 8089 (N + 1) : ℝ) := by
      simp [Sm, sum_range_succ]
    rw [this, ih, chi_eq, T_succ]
    push_cast
    ring

lemma T_add (n : ℕ) : T (n + 8089) = T n + 8089 := by
  induction n with
  | zero =>
    have := (ok_spec 8089 0 60 ok_true).2
    rw [T_zero] at this ⊢
    omega
  | succ n ih =>
    have e : n + 1 + 8089 = (n + 8089) + 1 := by omega
    rw [e, T_succ (n + 8089), T_succ n, ih, show n + 8089 + 1 = (n + 1) + 8089 by omega, code_add]
    omega

lemma T_bd (n : ℕ) : 9 + n ≤ 60 + T n ∧ 60 + T n ≤ 111 + n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 8089
    · have := (ok_spec 8089 0 60 ok_true).1 n h
      rw [T_zero, Nat.zero_add] at this
      omega
    · have h1 := ih (n - 8089) (by omega)
      have h2 := T_add (n - 8089)
      rw [show n - 8089 + 8089 = n by omega] at h2
      omega

lemma Sm_bd (N : ℕ) : -51 ≤ Sm N ∧ Sm N ≤ 51 := by
  rw [Sm_eq]
  obtain ⟨h1, h2⟩ := T_bd N
  have h1' : ((9 + N : ℕ) : ℝ) ≤ ((60 + T N : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((60 + T N : ℕ) : ℝ) ≤ ((111 + N : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  constructor <;> linarith

lemma Pm_succ (N : ℕ) : Pm (N + 1) = Pm N + (chi 8089 (N + 1) : ℝ) / ((N : ℝ) + 1) := by
  simp [Pm, sum_range_succ]

lemma Sm_succ (N : ℕ) : Sm (N + 1) = Sm N + (chi 8089 (N + 1) : ℝ) := by
  simp [Sm, sum_range_succ]

/-- an auxiliary monotone sequence -/
noncomputable def Fm (N : ℕ) : ℝ := Pm N - Sm N / ((N : ℝ) + 1) - 51 / ((N : ℝ) + 1)

lemma Fm_mono : Monotone Fm := by
  apply monotone_nat_of_le_succ
  intro N
  have hb := (Sm_bd (N + 1)).1
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN2 : (0 : ℝ) < (N : ℝ) + 1 + 1 := by positivity
  have key : Fm (N + 1) - Fm N = (Sm (N + 1) + 51) / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) := by
    unfold Fm
    rw [Pm_succ, Sm_succ]
    push_cast
    field_simp
    ring
  have : 0 ≤ (Sm (N + 1) + 51) / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) := by
    apply div_nonneg (by linarith) (by positivity)
  linarith

lemma Pm_lower (N : ℕ) (h : 8089 ≤ N) : Pm 8089 - 102 / 8090 ≤ Pm N := by
  have h1 := Fm_mono h
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have a1 : Fm N ≤ Pm N := by
    unfold Fm
    have : 0 ≤ (Sm N + 51) / ((N : ℝ) + 1) := div_nonneg (by linarith [(Sm_bd N).1]) hN.le
    have e : Sm N / ((N : ℝ) + 1) + 51 / ((N : ℝ) + 1) = (Sm N + 51) / ((N : ℝ) + 1) := by ring
    linarith
  have a2 : Pm 8089 - 102 / 8090 ≤ Fm 8089 := by
    unfold Fm
    have hs := (Sm_bd 8089).2
    push_cast
    norm_num
    linarith
  linarith

lemma chi_ge (n : ℕ) : (-1 : ℝ) ≤ (chi 8089 n : ℝ) := by
  rw [chi_eq]
  push_cast
  have : (0 : ℝ) ≤ (code n : ℝ) := Nat.cast_nonneg _
  linarith

lemma fAB_le (N : ℕ) : (fA N : ℝ) - fB N ≤ 1000000000 * Pm N := by
  induction N with
  | zero => simp [fA, fB, Pm]
  | succ N ih =>
    rw [Pm_succ]
    simp only [fA, fB]
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hd : (((1000000000 / (N + 1) : ℕ)) : ℝ) ≤ 1000000000 / ((N : ℝ) + 1) := by
      have := (Nat.cast_div_le : ((1000000000 / (N + 1) : ℕ) : ℝ) ≤
        ((1000000000 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
      push_cast at this
      exact this
    have hu : (1000000000 : ℝ) / ((N : ℝ) + 1) < ((1000000000 / (N + 1) : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hN]
      have := Nat.lt_mul_div_succ 1000000000 (Nat.succ_pos N)
      have h' : ((1000000000 : ℕ) : ℝ) < (((N + 1) * (1000000000 / (N + 1) + 1) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h'
      linarith
    by_cases hc : code (N + 1) = 2
    · rw [if_pos hc, if_pos hc, chi_eq, hc]
      push_cast
      have : (1000000000 : ℝ) * (Pm N + 1 / ((N : ℝ) + 1)) =
          1000000000 * Pm N + 1000000000 / ((N : ℝ) + 1) := by ring
      rw [this]
      linarith
    · rw [if_neg hc, if_neg hc]
      push_cast
      have hg := chi_ge (N + 1)
      have : (1000000000 : ℝ) * (Pm N + (chi 8089 (N + 1) : ℝ) / ((N : ℝ) + 1)) =
          1000000000 * Pm N + (chi 8089 (N + 1) : ℝ) * (1000000000 / ((N : ℝ) + 1)) := by ring
      rw [this]
      have hpos : (0 : ℝ) ≤ 1000000000 / ((N : ℝ) + 1) := by positivity
      nlinarith

lemma P_val : (3.962 : ℝ) ≤ Pm 8089 := by
  have h := fAB_le 8089
  have h2 : ((fB 8089 + 3962000000 : ℕ) : ℝ) ≤ (fA 8089 : ℝ) := by exact_mod_cast fAB
  push_cast at h2
  linarith

lemma gamma_lt : Real.eulerMascheroniConstant < 0.5812 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 128
  unfold Real.eulerMascheroniSeq' at h
  rw [if_neg (by norm_num)] at h
  have hH : (harmonic 128 : ℚ) < 54332 / 10000 := by
    unfold harmonic
    decide +kernel
  have hH' : ((harmonic 128 : ℚ) : ℝ) < ((54332 / 10000 : ℚ) : ℝ) := Rat.cast_lt.mpr hH
  push_cast at hH'
  have hl : Real.log ((128 : ℕ) : ℝ) = 7 * Real.log 2 := by
    rw [show ((128 : ℕ) : ℝ) = (2 : ℝ) ^ 7 by norm_num, Real.log_pow]
    norm_num
  rw [hl] at h
  have := Real.log_two_gt_d9
  linarith

lemma exp_gamma_lt : Real.exp Real.eulerMascheroniConstant < 1.7883 := by
  have h1 : Real.exp Real.eulerMascheroniConstant < Real.exp 0.5812 :=
    Real.exp_lt_exp.mpr gamma_lt
  have h2 := Real.exp_bound' (x := 0.5812) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  have h3 : (∑ m ∈ Finset.range 8, (0.5812 : ℝ) ^ m / m.factorial) +
      (0.5812 : ℝ) ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) < 1.7883 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  linarith

lemma loglog_lt : Real.log (Real.log ((8089 : ℕ) : ℝ)) < 2.1974 := by
  have e9 : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1 : Real.log ((8089 : ℕ) : ℝ) < 9 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), e9]
    have := Real.exp_one_gt_d9
    calc ((8089 : ℕ) : ℝ) < (2.7182818283 : ℝ) ^ 9 := by norm_num
      _ < Real.exp 1 ^ 9 := by gcongr
  have h0 : 0 < Real.log ((8089 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have h2 : Real.log (Real.log ((8089 : ℕ) : ℝ)) < Real.log 9 := Real.log_lt_log h0 h1
  have h3 : Real.log 3 < 1.0987 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 1.0987) (by norm_num) 10
    have h4 : (3 : ℝ) < ∑ i ∈ Finset.range 10, (1.0987 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    linarith
  have h5 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  generalize Real.log (Real.log ((8089 : ℕ) : ℝ)) = t at *
  linarith

lemma cauchy : CauchySeq Pm := by
  have hf : Antitone (fun j : ℕ => 1 / ((j : ℝ) + 1)) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le ha (by linarith)
  have h := hf.cauchySeq_series_mul_of_tendsto_zero_of_bounded
    (z := fun j : ℕ => (chi 8089 (j + 1) : ℝ)) (b := 51)
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => by
      rw [Real.norm_eq_abs, abs_le]
      exact Sm_bd n)
  have e : Pm = fun n => ∑ i ∈ range n, (1 / ((i : ℝ) + 1)) • (chi 8089 (i + 1) : ℝ) := by
    funext n
    unfold Pm
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul]
    ring
  rw [e]
  exact h

end OMA.P_mo_434445

theorem OMA.solution : type_of% @OMA.S_mo_434445.main := by
  refine ⟨8089, by norm_num, Or.inl ⟨(by norm_num : Nat.Prime 8089).squarefree, by norm_num⟩,
    ⟨126641737782008165258837170340376209400817701901770225529127780406079641019968,
      1408086852982340981803046796940058181198420437615859315377579235666589143565,
      by norm_num⟩, ?_⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete OMA.P_mo_434445.cauchy
  refine ⟨L, hL, ?_⟩
  have hge : OMA.P_mo_434445.Pm 8089 - 102 / 8090 ≤ L := by
    apply ge_of_tendsto hL
    filter_upwards [Filter.eventually_ge_atTop 8089] with N hN
    exact OMA.P_mo_434445.Pm_lower N hN
  have h1 := OMA.P_mo_434445.P_val
  have h2 := OMA.P_mo_434445.exp_gamma_lt
  have h3 := OMA.P_mo_434445.loglog_lt
  have h4 : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have h5 : Real.exp Real.eulerMascheroniConstant * Real.log (Real.log ((8089 : ℕ) : ℝ))
      < 1.7883 * 2.1974 := by
    have h6 : 0 < Real.log (Real.log ((8089 : ℕ) : ℝ)) := by
      apply Real.log_pos
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      have e1 : Real.exp 1 < 8089 := by linarith
      exact_mod_cast e1
    nlinarith
  have h7 : (1.7883 : ℝ) * 2.1974 < 3.962 - 102 / 8090 := by norm_num
  generalize Real.exp Real.eulerMascheroniConstant *
    Real.log (Real.log ((8089 : ℕ) : ℝ)) = t at *
  linarith
