import OMAStatements.S_mo_119182
import Mathlib

namespace OMA.P119182

open OMA.S_mo_119182

noncomputable section

/-- `S n p = 1 + p/n + p(p-1)/n^2 + ...`. -/
def S (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | p + 1 => 1 + ((p : ℝ) + 1) / n * S n p

/-- The second auxiliary sequence. -/
def U (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | p + 1 => S n p + (p : ℝ) / n * U n p

lemma S_zero (n : ℕ) : S n 0 = 1 := rfl
lemma S_succ (n p : ℕ) : S n (p + 1) = 1 + ((p : ℝ) + 1) / n * S n p := rfl
lemma U_zero (n : ℕ) : U n 0 = 0 := rfl
lemma U_succ (n p : ℕ) : U n (p + 1) = S n p + (p : ℝ) / n * U n p := rfl

lemma one_le_S (n p : ℕ) : 1 ≤ S n p := by
  induction p with
  | zero => simp [S_zero]
  | succ p ih =>
    rw [S_succ]
    have : 0 ≤ ((p : ℝ) + 1) / n * S n p := by positivity
    linarith

lemma U_nonneg (n p : ℕ) : 0 ≤ U n p := by
  induction p with
  | zero => simp [U_zero]
  | succ p ih =>
    rw [U_succ]
    have := one_le_S n p
    have : 0 ≤ (p : ℝ) / n * U n p := by positivity
    linarith

lemma S_le_U (n p : ℕ) : S n p ≤ U n (p + 1) := by
  rw [U_succ]
  have := U_nonneg n p
  have : 0 ≤ (p : ℝ) / n * U n p := by positivity
  linarith

lemma S_le_div (n p : ℕ) (hp : p < n) : S n p ≤ (n : ℝ) / ((n : ℝ) - p) := by
  induction p with
  | zero =>
    have hn : (0 : ℝ) < n := by exact_mod_cast hp
    simp [S_zero, div_self hn.ne']
  | succ p ih =>
    have ih' := ih (by omega)
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hx : (0 : ℝ) < (n : ℝ) - ((p : ℝ) + 1) := by
      have : ((p + 1 : ℕ) : ℝ) < n := by exact_mod_cast hp
      push_cast at this
      linarith
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [S_succ]
    push_cast
    have h1 : ((p : ℝ) + 1) / n * S n p ≤ ((p : ℝ) + 1) / n * ((n : ℝ) / ((n : ℝ) - p)) :=
      mul_le_mul_of_nonneg_left ih' (by positivity)
    have h2 : ((p : ℝ) + 1) / n * ((n : ℝ) / ((n : ℝ) - p)) = ((p : ℝ) + 1) / ((n : ℝ) - p) := by
      have : (n : ℝ) - p ≠ 0 := by linarith
      field_simp
    have h3 : ((p : ℝ) + 1) / ((n : ℝ) - p) ≤ ((p : ℝ) + 1) / ((n : ℝ) - ((p : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) hx (by linarith)
    have h4 : (n : ℝ) / ((n : ℝ) - ((p : ℝ) + 1))
        = 1 + ((p : ℝ) + 1) / ((n : ℝ) - ((p : ℝ) + 1)) := by
      field_simp
      ring
    rw [h4]
    linarith

lemma S_step (n p : ℕ) (hp : p + 1 ≤ n) : S n (p + 1) ≤ S n p + 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ((p : ℝ) + 1) / n ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast hp
  have h2 := one_le_S n p
  rw [S_succ]
  nlinarith

lemma S_le_add (n q j : ℕ) (h : q + j ≤ n) : S n (q + j) ≤ S n q + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    have h2 := S_step n (q + j) (by omega)
    rw [← add_assoc]
    push_cast
    linarith

lemma S_le_sqrt (n p : ℕ) (hn : 2 ≤ n) (hp : p ≤ n - 2) : S n p ≤ 2 * Real.sqrt n := by
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.sqrt n + 1 := ⟨_, rfl⟩
  have hk1 : n < k * k := by rw [hk]; exact Nat.lt_succ_sqrt n
  have hk2 : k ≤ n := by
    have := Nat.sqrt_lt_self (by omega : 1 < n)
    omega
  have hk3 : 2 ≤ k := by
    have : 1 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]; omega
    omega
  have hs0 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hk4 : (k : ℝ) ≤ Real.sqrt n + 1 := by
    rw [hk]; push_cast
    have := Real.nat_sqrt_le_real_sqrt (a := n)
    linarith
  have hk5 : Real.sqrt n ≤ k := by
    have h : (n : ℝ) < (k : ℝ) * k := by exact_mod_cast hk1
    by_contra hc
    rw [not_le] at hc
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hdiv : (n : ℝ) / k ≤ Real.sqrt n := by
    rw [div_le_iff₀ hkpos]
    nlinarith
  -- bound at q = n - k
  have hq : ∀ q : ℕ, q ≤ n - k → S n q ≤ Real.sqrt n := by
    intro q hq
    have h1 := S_le_div n q (by omega)
    have h2 : (k : ℝ) ≤ (n : ℝ) - q := by
      have : q + k ≤ n := by omega
      have : ((q + k : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this
      linarith
    have h3 : (n : ℝ) / ((n : ℝ) - q) ≤ (n : ℝ) / k :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hkpos h2
    linarith
  by_cases hc : p ≤ n - k
  · have := hq p hc
    linarith
  · have h1 := S_le_add n (n - k) (p - (n - k)) (by omega)
    have h2 : n - k + (p - (n - k)) = p := by omega
    rw [h2] at h1
    have h3 := hq (n - k) le_rfl
    have h4 : ((p - (n - k) : ℕ) : ℝ) ≤ (k : ℝ) - 2 := by
      have : p - (n - k) + 2 ≤ k := by omega
      have : ((p - (n - k) + 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast this
      push_cast at this
      linarith
    linarith

lemma U_le (n : ℕ) (B : ℝ) (hB : ∀ p, p ≤ n - 2 → S n p ≤ B) (p : ℕ) (hp : p ≤ n - 2) :
    U n (p + 1) ≤ B * S n p := by
  have hB0 : 0 ≤ B := by
    have := hB 0 (Nat.zero_le _)
    have := one_le_S n 0
    linarith
  induction p with
  | zero =>
    have := hB 0 (Nat.zero_le _)
    rw [U_succ, U_zero, S_zero] at *
    simp
    linarith
  | succ p ih =>
    have ih' := ih (by omega)
    have h1 := hB (p + 1) hp
    rw [U_succ, S_succ n p]
    push_cast
    have h2 : ((p : ℝ) + 1) / n * U n (p + 1) ≤ ((p : ℝ) + 1) / n * (B * S n p) :=
      mul_le_mul_of_nonneg_left ih' (by positivity)
    rw [S_succ n p] at h1
    nlinarith

lemma chain (f : ℕ → ℝ) (q j : ℕ) (a r : ℝ) (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : ∀ i, i < j → a + r * f (q + i) ≤ f (q + i + 1)) (hq : 0 ≤ f q) :
    a * j * r ^ j ≤ f (q + j) := by
  induction j with
  | zero => simpa using hq
  | succ j ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have h1 := h j (by omega)
    have h2 : r ^ (j + 1) ≤ 1 := pow_le_one₀ hr0 hr1
    have h3 : r * (a * j * r ^ j) ≤ r * f (q + j) := mul_le_mul_of_nonneg_left ih' hr0
    have h4 : a * r ^ (j + 1) ≤ a * 1 := mul_le_mul_of_nonneg_left h2 ha
    rw [← add_assoc]
    push_cast
    have h5 : r * (a * j * r ^ j) = a * j * r ^ (j + 1) := by ring
    nlinarith

lemma pow_half (n k j : ℕ) (hk : 4 * k * k ≤ n) (hj : j ≤ k) (hn : 0 < n) :
    (1 : ℝ) / 2 ≤ (1 - 2 * (k : ℝ) / n) ^ j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : 4 * (k : ℝ) * k ≤ n := by exact_mod_cast hk
  have hjr : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx : 2 * (k : ℝ) / n ≤ 1 := by
    rw [div_le_one hn']
    have : (k : ℝ) ≤ (k : ℝ) * k ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · right; exact h
      · left
        have : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    rcases this with h | h
    · nlinarith
    · subst h; simp
  have h1 := one_add_mul_le_pow (a := -(2 * (k : ℝ) / n)) (by linarith) j
  have h2 : (j : ℝ) * (2 * (k : ℝ) / n) ≤ 1 / 2 := by
    have : (j : ℝ) * (2 * (k : ℝ) / n) = (2 * j * k) / n := by ring
    rw [this, div_le_iff₀ hn']
    nlinarith
  have h3 : (1 : ℝ) + -(2 * (k : ℝ) / n) = 1 - 2 * (k : ℝ) / n := by ring
  rw [h3] at h1
  linarith

lemma r_le (n k m : ℕ) (hn : 0 < n) (hm : n ≤ m + 2 * k) :
    1 - 2 * (k : ℝ) / n ≤ (m : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) ≤ (m : ℝ) + 2 * k := by exact_mod_cast hm
  rw [le_div_iff₀ hn']
  have e : (1 - 2 * (k : ℝ) / n) * n = n - 2 * k := by
    field_simp
  rw [e]
  linarith

lemma S_lower (n k p : ℕ) (hk : 4 * k * k ≤ n) (hk1 : 1 ≤ k) (hp : n ≤ p + k) :
    (k : ℝ) / 2 ≤ S n p := by
  have hn : 0 < n := by nlinarith
  have h2k : 2 * k ≤ n := by nlinarith
  have hr0 : (0 : ℝ) ≤ 1 - 2 * (k : ℝ) / n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : 2 * (k : ℝ) ≤ n := by exact_mod_cast h2k
    have : 2 * (k : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact this
    linarith
  have hr1 : 1 - 2 * (k : ℝ) / n ≤ 1 := by
    have : (0 : ℝ) ≤ 2 * (k : ℝ) / n := by positivity
    linarith
  have h := chain (S n) (p - k) k 1 (1 - 2 * (k : ℝ) / n) zero_le_one hr0 hr1 (by
    intro i hi
    rw [S_succ]
    have h1 := r_le n k (p - k + i + 1) hn (by omega)
    have h2 := one_le_S n (p - k + i)
    push_cast at h1
    push_cast
    nlinarith) (by have := one_le_S n (p - k); linarith)
  have h3 := pow_half n k k hk le_rfl hn
  have h4 : p - k + k = p := by omega
  rw [h4] at h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma U_lower (n k : ℕ) (hk : 4 * k * k ≤ n) (hk1 : 1 ≤ k) :
    (k : ℝ) * ((k : ℝ) - 1) / 4 ≤ U n (n - 1) := by
  have hn : 0 < n := by nlinarith
  have h2k : 2 * k ≤ n := by nlinarith
  have hr0 : (0 : ℝ) ≤ 1 - 2 * (k : ℝ) / n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : 2 * (k : ℝ) ≤ n := by exact_mod_cast h2k
    have : 2 * (k : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact this
    linarith
  have hr1 : 1 - 2 * (k : ℝ) / n ≤ 1 := by
    have : (0 : ℝ) ≤ 2 * (k : ℝ) / n := by positivity
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h := chain (U n) (n - k) (k - 1) ((k : ℝ) / 2) (1 - 2 * (k : ℝ) / n) (by positivity)
    hr0 hr1 (by
    intro i hi
    rw [U_succ]
    have h1 := r_le n k (n - k + i) hn (by omega)
    have h2 := S_lower n k (n - k + i) hk hk1 (by omega)
    have h3 := U_nonneg n (n - k + i)
    have h4 : (1 - 2 * (k : ℝ) / n) * U n (n - k + i)
        ≤ ((n - k + i : ℕ) : ℝ) / n * U n (n - k + i) :=
      mul_le_mul_of_nonneg_right h1 h3
    linarith) (U_nonneg n _)
  have h3 := pow_half n k (k - 1) hk (by omega) hn
  have h4 : n - k + (k - 1) = n - 1 := by omega
  rw [h4] at h
  have h5 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]; simp
  rw [h5] at h
  have h6 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have h7 : (0 : ℝ) ≤ (k : ℝ) / 2 * ((k : ℝ) - 1) := by positivity
  nlinarith

lemma U_lower' (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) / 144 ≤ U n (n - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.sqrt (n / 4) := ⟨_, rfl⟩
  have h1 : k * k ≤ n / 4 := by rw [hk]; exact Nat.sqrt_le (n / 4)
  have h2 : n / 4 < (k + 1) * (k + 1) := by rw [hk]; exact Nat.lt_succ_sqrt (n / 4)
  have h3 : 4 * k * k ≤ n := by
    have := Nat.mul_div_le n 4
    nlinarith
  have h4 : n < 4 * ((k + 1) * (k + 1)) := by omega
  have h4r : (n : ℝ) < 4 * (((k : ℝ) + 1) * ((k : ℝ) + 1)) := by exact_mod_cast h4
  by_cases hk2 : 2 ≤ k
  · have h5 := U_lower n k h3 (by omega)
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    nlinarith
  · have h5 : S n (n - 2) ≤ U n (n - 2 + 1) := S_le_U n (n - 2)
    have h6 : n - 2 + 1 = n - 1 := by omega
    rw [h6] at h5
    have h7 := one_le_S n (n - 2)
    have : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

lemma rpow_three_half (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rcases hn.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num)]; simp
  · rw [Real.rpow_add h, Real.rpow_one]

/-- The algebraic identity behind the `M` recurrence. -/
lemma key_identity (n c d s u : ℝ) (p : ℝ) (hn : n ≠ 0) (hd : d = c / n - 1) :
    1 + (n - (p + 2) - 1) / n * c + 2 / n * (c - d * (1 + (p + 1) / n * s))
        + ((p + 2) - 1) / n * (c + s - 2 * d / n * u)
      = c + (1 + (p + 1) / n * s) - 2 * d / n * ((1 + (p + 1) / n * s) + (p + 1) / n * u) := by
  subst hd
  field_simp
  ring

lemma N_identity (n c d s : ℝ) (p : ℝ) (hn : n ≠ 0) (hd : d = c / n - 1) :
    1 + (n - (p + 1) - 1) / n * c + (p + 1) / n * (c - d * s)
      = c - d * (1 + (p + 1) / n * s) := by
  subst hd
  field_simp
  ring

/-- Every solution has the explicit shape. -/
lemma solution_shape (n : ℕ) (hn : 2 ≤ n) (M N : ℕ → ℝ) (h : IsSolution n M N) :
    S n (n - 2) = 2 * (M (n - 1) / n - 1) / n * U n (n - 1) := by
  obtain ⟨hM, hN, hM1, hN0⟩ := h
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  set c := M (n - 1) with hc
  obtain ⟨d, hd⟩ : ∃ d, d = c / n - 1 := ⟨_, rfl⟩
  rw [← hd]
  have eN : ∀ p, p ≤ n - 2 → N p = c - d * S n p := by
    intro p
    induction p with
    | zero =>
      intro _
      rw [hN0, S_zero, hd]
      field_simp
      ring
    | succ p ih =>
      intro hp
      rw [hN (p + 1) (by omega) hp, Nat.add_sub_cancel, ih (by omega), S_succ]
      push_cast
      exact N_identity n c d (S n p) p hn0 hd
  have eM : ∀ p, p ≤ n - 2 → M (p + 1) = c + S n p - 2 * d / n * U n (p + 1) := by
    intro p
    induction p with
    | zero =>
      intro _
      rw [zero_add, hM1, eN 0 (Nat.zero_le _), U_succ, U_zero, S_zero, hd]
      field_simp
      ring
    | succ p ih =>
      intro hp
      have e1 := hM (p + 1 + 1) (by omega) (by omega)
      have e2 : p + 1 + 1 - 1 = p + 1 := by omega
      rw [e2, eN (p + 1) hp, ih (by omega)] at e1
      rw [e1, U_succ n (p + 1), S_succ]
      push_cast
      have := key_identity n c d (S n p) (U n (p + 1)) p hn0 hd
      rw [show (p : ℝ) + 1 + 1 = (p : ℝ) + 2 by ring]
      exact this
  have e := eM (n - 2) le_rfl
  have e3 : n - 2 + 1 = n - 1 := by omega
  rw [e3] at e
  linarith

lemma exists_solution (n : ℕ) (hn : 2 ≤ n) : ∃ M N : ℕ → ℝ, IsSolution n M N := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hu : 0 < U n (n - 1) := by
    have := U_lower' n hn
    have : (0 : ℝ) < (n : ℝ) / 144 := by positivity
    linarith
  obtain ⟨d, hd⟩ : ∃ d, d = n * S n (n - 2) / (2 * U n (n - 1)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = n * (1 + d) := ⟨_, rfl⟩
  have hdc : d = c / n - 1 := by
    rw [hc]; field_simp; ring
  have hkey : S n (n - 2) - 2 * d / n * U n (n - 1) = 0 := by
    rw [hd]; field_simp; ring
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, ∀ p, M p = c + S n (p - 1) - 2 * d / n * U n p :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℝ, ∀ p, N p = c - d * S n p := ⟨_, fun _ => rfl⟩
  have hc' : M (n - 1) = c := by
    rw [hM]
    have : n - 1 - 1 = n - 2 := by omega
    rw [this]
    linarith
  refine ⟨M, N, ?_, ?_, ?_, ?_⟩
  · intro p hp2 hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have e1 : q + 2 - 1 = q + 1 := by omega
    rw [hc', e1, hM (q + 2), hM (q + 1), hN (q + 1)]
    have e2 : q + 2 - 1 = q + 1 := by omega
    have e3 : q + 1 - 1 = q := by omega
    rw [e2, e3, U_succ n (q + 1), S_succ]
    push_cast
    exact (key_identity n c d (S n q) (U n (q + 1)) q hn0 hdc).symm
  · intro p hp1 hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hc', Nat.add_sub_cancel, hN (q + 1), hN q, S_succ]
    push_cast
    exact (N_identity n c d (S n q) q hn0 hdc).symm
  · rw [hc', hM 1, hN 0, show (1 : ℕ) - 1 = 0 from rfl, U_succ, U_zero, S_zero, hdc]
    field_simp
    ring
  · rw [hc', hN 0, S_zero, hdc]
    field_simp
    ring

lemma bounds (n : ℕ) (hn : 2 ≤ n) (M N : ℕ → ℝ) (h : IsSolution n M N) :
    1 / 4 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ M (n - 1) ∧ M (n - 1) ≤ 145 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hsh := solution_shape n hn M N h
  rw [rpow_three_half]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨d, hd⟩ : ∃ d, d = M (n - 1) / n - 1 := ⟨_, rfl⟩
  rw [← hd] at hsh
  have hc : M (n - 1) = n * (1 + d) := by
    rw [hd]; field_simp; ring
  obtain ⟨s, hs⟩ : ∃ s, s = S n (n - 2) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = U n (n - 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt n := ⟨_, rfl⟩
  rw [← hs, ← hu] at hsh
  rw [hc, ← ht]
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have htt : t * t = n := by rw [ht]; exact Real.mul_self_sqrt hnpos.le
  have ht1 : 1 ≤ t := by nlinarith
  have hs1 : 1 ≤ s := by rw [hs]; exact one_le_S n _
  have hs2 : s ≤ 2 * t := by rw [hs, ht]; exact S_le_sqrt n (n - 2) hn le_rfl
  have hu1 : (n : ℝ) / 144 ≤ u := by rw [hu]; exact U_lower' n hn
  have hu2 : u ≤ 2 * t * s := by
    have := U_le n (2 * Real.sqrt n) (fun p hp => S_le_sqrt n p hn hp) (n - 2) le_rfl
    have e : n - 2 + 1 = n - 1 := by omega
    rw [e] at this
    rw [hu, hs, ht]; exact this
  have hupos : 0 < u := by
    have : (0 : ℝ) < (n : ℝ) / 144 := by positivity
    linarith
  have hsu : (n : ℝ) * s = 2 * d * u := by
    rw [hsh]; field_simp
  have hd0 : 0 ≤ d := by
    by_contra hneg
    rw [not_le] at hneg
    have : 2 * d * u < 0 := by nlinarith
    have : 0 < (n : ℝ) * s := by positivity
    linarith
  -- lower: t <= 4 d
  have hlow : t ≤ 4 * d := by
    have h1 : (n : ℝ) * s ≤ 2 * d * (2 * t * s) := by
      rw [hsu]; exact mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h2 : (n : ℝ) ≤ 4 * d * t := by
      have : (n : ℝ) * s ≤ (4 * d * t) * s := by linarith
      exact le_of_mul_le_mul_right this (by linarith)
    have h3 : t * t ≤ 4 * d * t := by rw [htt]; exact h2
    exact le_of_mul_le_mul_right h3 (by linarith)
  have hup : d ≤ 144 * t := by
    have h1 : 2 * d * ((n : ℝ) / 144) ≤ (n : ℝ) * s := by
      rw [hsu]; exact mul_le_mul_of_nonneg_left hu1 (by positivity)
    have h2 : d * (n : ℝ) ≤ (72 * s) * n := by linarith
    have h3 : d ≤ 72 * s := le_of_mul_le_mul_right h2 hnpos
    linarith
  constructor
  · nlinarith
  · nlinarith

end

end OMA.P119182

theorem OMA.solution : type_of% @OMA.S_mo_119182.main :=
  ⟨1 / 4, 145, by norm_num, by norm_num, fun n hn =>
    ⟨OMA.P119182.exists_solution n hn, fun M N h => OMA.P119182.bounds n hn M N h⟩⟩
