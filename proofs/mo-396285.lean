import OMAStatements.S_mo_396285
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.S_mo_396285

private lemma sumSq_nonneg (v : ℕ → ℤ) : ∀ n : ℕ, 0 ≤ sumSq v n
  | 0 => le_refl 0
  | n + 1 => add_nonneg (sumSq_nonneg v n) (sq_nonneg (v n))

private lemma sq_le_sumSq (v : ℕ → ℤ) : ∀ n i : ℕ, i < n → v i ^ 2 ≤ sumSq v n
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · have ih := sq_le_sumSq v n i h
      have hsq : 0 ≤ v n ^ 2 := sq_nonneg (v n)
      unfold sumSq
      linarith
    · have hsum := sumSq_nonneg v i
      unfold sumSq
      linarith

private lemma int_bounds_of_sq_le (z B : ℤ) (h : z ^ 2 ≤ B) :
    z ^ 2 ≤ B ∧ -B ≤ z ∧ z ≤ B := by
  have h1 : 0 ≤ z * (z - 1) := by
    rcases le_or_gt z 0 with hz | hz
    · exact mul_nonneg_of_nonpos_of_nonpos hz (by linarith)
    · exact mul_nonneg (by linarith) (by omega)
  have h2 : 0 ≤ z * (z + 1) := by
    rcases le_or_gt z 0 with hz | hz
    · rcases eq_or_lt_of_le hz with rfl | hlt
      · norm_num
      · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
    · exact mul_nonneg (by linarith) (by linarith)
  have hle : z ≤ z ^ 2 := by nlinarith
  have hge : -(z ^ 2) ≤ z := by nlinarith
  exact ⟨h, by linarith, by linarith⟩

private lemma two_dvd_mul_one_sub (a : ℤ) : 2 ∣ a * (1 - a) := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k * (1 - (k + k)), ?_⟩
    ring
  · refine ⟨-(2 * k + 1) * k, ?_⟩
    ring

private lemma two_dvd_dotN_sub_sumSq (x u : ℕ → ℤ) :
    ∀ n : ℕ, (∀ i, i < n → ∃ m : ℤ, x i = 2 * m + 1) → 2 ∣ (dotN x u n - sumSq u n)
  | 0, _ => ⟨0, rfl⟩
  | n + 1, hx => by
    have ih := two_dvd_dotN_sub_sumSq x u n (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    rcases ih with ⟨a, ha⟩
    rcases hx n (Nat.lt_succ_self n) with ⟨m, hm⟩
    rcases two_dvd_mul_one_sub (u n) with ⟨b, hb⟩
    refine ⟨a + m * u n + b, ?_⟩
    unfold dotN sumSq
    rw [hm]
    linarith

private lemma dotN_zero_right (v : ℕ → ℤ) : ∀ n : ℕ, dotN v (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by
    unfold dotN
    rw [dotN_zero_right v n]
    ring

private lemma sumSq_zero : ∀ n : ℕ, sumSq (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by
    unfold sumSq
    rw [sumSq_zero n]
    ring

private lemma dotN_indicator (v : ℕ → ℤ) (i : ℕ) :
    ∀ n : ℕ, dotN v (fun k => if k = i then 1 else 0) n = if i < n then v i else 0
  | 0 => by simp [dotN]
  | n + 1 => by
    unfold dotN
    rw [dotN_indicator v i n]
    by_cases h1 : i < n
    · have hne : n ≠ i := Nat.ne_of_gt h1
      have h2 : i < n + 1 := Nat.lt_succ_of_lt h1
      simp [h1, h2, hne]
    · by_cases h2 : i = n
      · subst h2
        simp [Nat.lt_irrefl, Nat.lt_succ_self]
      · have h3 : ¬ (i < n + 1) := by omega
        have hne : n ≠ i := Ne.symm h2
        simp [h1, h3, hne]

private lemma sumSq_indicator (i : ℕ) :
    ∀ n : ℕ, sumSq (fun k => if k = i then (1 : ℤ) else 0) n = if i < n then 1 else 0
  | 0 => by simp [sumSq]
  | n + 1 => by
    unfold sumSq
    rw [sumSq_indicator i n]
    by_cases h1 : i < n
    · have hne : n ≠ i := Nat.ne_of_gt h1
      have h2 : i < n + 1 := Nat.lt_succ_of_lt h1
      simp [h1, h2, hne]
    · by_cases h2 : i = n
      · subst h2
        simp [Nat.lt_irrefl, Nat.lt_succ_self]
      · have h3 : ¬ (i < n + 1) := by omega
        have hne : n ≠ i := Ne.symm h2
        simp [h1, h3, hne]

private lemma isCharacteristic_iff_allOdd (bp bm : ℕ) (x y : ℕ → ℤ) :
    isCharacteristic bp bm x y ↔ allOdd bp bm x y := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have h0 := h (fun k => if k = i then 1 else 0) (fun _ => 0)
      unfold interPair interSq at h0
      rw [dotN_indicator x i bp, sumSq_indicator i bp, dotN_zero_right y bm, sumSq_zero bm] at h0
      simp only [hi, ↓reduceIte, sub_zero] at h0
      rcases h0 with ⟨m, hm⟩
      exact ⟨m, by linarith⟩
    · have h0 := h (fun _ => 0) (fun k => if k = j then 1 else 0)
      unfold interPair interSq at h0
      rw [dotN_zero_right x bp, sumSq_zero bp, dotN_indicator y j bm, sumSq_indicator j bm] at h0
      simp only [hj, ↓reduceIte, zero_sub] at h0
      rcases h0 with ⟨m, hm⟩
      exact ⟨-m, by linarith⟩
  · rintro ⟨hx, hy⟩ u w
    have hx' := two_dvd_dotN_sub_sumSq x u bp hx
    have hy' := two_dvd_dotN_sub_sumSq y w bm hy
    rcases hx' with ⟨a, ha⟩
    rcases hy' with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    unfold interPair interSq
    linarith

private lemma sumSq_sub_zero_eq (v w : ℕ → ℤ) (h : ∀ j, 1 ≤ j → v j = w j) :
    ∀ m : ℕ, sumSq v (m + 1) - v 0 ^ 2 = sumSq w (m + 1) - w 0 ^ 2
  | 0 => by simp [sumSq]
  | m + 1 => by
    have ih := sumSq_sub_zero_eq v w h m
    have heq := h (m + 1) (by omega)
    unfold sumSq
    rw [heq]
    linarith

private lemma sumSq_sub_zero_one_eq (v w : ℕ → ℤ) (h : ∀ j, 2 ≤ j → v j = w j) :
    ∀ m : ℕ, sumSq v (m + 2) - v 0 ^ 2 - v 1 ^ 2 = sumSq w (m + 2) - w 0 ^ 2 - w 1 ^ 2
  | 0 => by
    simp [sumSq] <;> ring
  | m + 1 => by
    have ih := sumSq_sub_zero_one_eq v w h m
    have heq := h (m + 2) (by omega)
    unfold sumSq
    rw [heq]
    linarith

private lemma dotN_sub_zero_one_eq (ω v w : ℕ → ℤ) (h : ∀ j, 2 ≤ j → v j = w j) :
    ∀ m : ℕ, dotN ω v (m + 2) - ω 0 * v 0 - ω 1 * v 1 =
      dotN ω w (m + 2) - ω 0 * w 0 - ω 1 * w 1
  | 0 => by
    simp [dotN] <;> ring
  | m + 1 => by
    have ih := dotN_sub_zero_one_eq ω v w h m
    have heq := h (m + 2) (by omega)
    unfold dotN
    rw [heq]
    linarith

private lemma exists_k_shiftASD0 (V y0 T : ℤ) :
    ∃ k : ℤ, V - 4 * k * y0 - 4 * k ^ 2 < T := by
  refine ⟨|y0| + |T| + |V| + 1, ?_⟩
  have hk1 : 1 ≤ |y0| + |T| + |V| + 1 := by
    linarith [abs_nonneg y0, abs_nonneg T, abs_nonneg V]
  have hk2 : 1 ≤ |y0| + |T| + |V| + 1 + y0 := by
    have := neg_abs_le y0
    have := abs_nonneg T
    have := abs_nonneg V
    linarith
  have hprod : |y0| + |T| + |V| + 1 ≤ (|y0| + |T| + |V| + 1) * (|y0| + |T| + |V| + 1 + y0) :=
    le_mul_of_one_le_right (by linarith) hk2
  have hV : V ≤ |V| := le_abs_self V
  have hT : -|T| ≤ T := neg_abs_le T
  have h0 : 0 ≤ |y0| := abs_nonneg y0
  nlinarith

private lemma exists_k_kahlerTwistASD (V d T : ℤ) :
    ∃ k : ℤ, V - 4 * k * d - 8 * k ^ 2 < T := by
  refine ⟨|d| + |T| + |V| + 1, ?_⟩
  have hk1 : 1 ≤ |d| + |T| + |V| + 1 := by
    linarith [abs_nonneg d, abs_nonneg T, abs_nonneg V]
  have hk2 : 1 ≤ 2 * (|d| + |T| + |V| + 1) + d := by
    have := neg_abs_le d
    have := abs_nonneg T
    have := abs_nonneg V
    linarith
  have hprod : |d| + |T| + |V| + 1 ≤ (|d| + |T| + |V| + 1) * (2 * (|d| + |T| + |V| + 1) + d) :=
    le_mul_of_one_le_right (by linarith) hk2
  have hV : V ≤ |V| := le_abs_self V
  have hT : -|T| ≤ T := neg_abs_le T
  have h0 : 0 ≤ |d| := abs_nonneg d
  nlinarith

end OMA.S_mo_396285

theorem OMA.solution : type_of% @OMA.S_mo_396285.main := by
  open OMA.S_mo_396285 in
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro bp bm x y
    exact isCharacteristic_iff_allOdd bp bm x y
  · intro bp bm x y B D hB hD
    dsimp only
    unfold swVirtDim4 interSq at hD
    have hy : sumSq y bm ≤ B - (4 + 5 * (bp : ℤ) - (bm : ℤ) + D) := by linarith
    have htot : totalEnergy bp bm x y ≤ 2 * B - (4 + 5 * (bp : ℤ) - (bm : ℤ) + D) := by
      unfold totalEnergy
      linarith
    refine ⟨hy, htot, fun i hi => ?_, fun j hj => ?_⟩
    · exact int_bounds_of_sq_le (x i) B (le_trans (sq_le_sumSq x bp i hi) hB)
    · exact int_bounds_of_sq_le (y j) (B - (4 + 5 * (bp : ℤ) - (bm : ℤ) + D))
        (le_trans (sq_le_sumSq y bm j hj) hy)
  · intro bp x y B hB
    refine ⟨rfl, fun i hi => int_bounds_of_sq_le (x i) B (le_trans (sq_le_sumSq x bp i hi) hB)⟩
  · intro bp bm hbm x₀ y₀ B hc _
    rw [isCharacteristic_iff_allOdd] at hc
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hbm
    have hsum : ∀ k : ℤ, sumSq (shiftASD0 y₀ k) bm = sumSq y₀ bm + 4 * k * y₀ 0 + 4 * k ^ 2 := by
      intro k
      subst hm
      have heq := sumSq_sub_zero_eq (shiftASD0 y₀ k) y₀ (fun j hj => by
        simp [shiftASD0, show j ≠ 0 by omega]) m
      have h0 : shiftASD0 y₀ k 0 = y₀ 0 + 2 * k := by simp [shiftASD0]
      rw [h0] at heq
      linarith
    have hinter : ∀ k : ℤ, interSq bp bm x₀ (shiftASD0 y₀ k) =
        interSq bp bm x₀ y₀ - 4 * k * y₀ 0 - 4 * k ^ 2 := by
      intro k
      unfold interSq
      rw [hsum k]
      ring
    refine ⟨fun k => ?_, fun k₁ k₂ h => ?_, hinter, fun T => ?_⟩
    · rw [isCharacteristic_iff_allOdd]
      refine ⟨hc.1, fun j hj => ?_⟩
      rcases hc.2 j hj with ⟨r, hr⟩
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨r + k, ?_⟩
        simp [shiftASD0, hr]
        ring
      · refine ⟨r, ?_⟩
        simp [shiftASD0, hj0, hr]
    · have h0 := congr_fun h 0
      simp [shiftASD0] at h0
      linarith
    · obtain ⟨k, hk⟩ := exists_k_shiftASD0 (swVirtDim4 bp bm x₀ y₀) (y₀ 0) T
      refine ⟨k, ?_⟩
      unfold swVirtDim4 at hk ⊢
      rw [hinter k]
      linarith
  · intro bp bm _ hbm x₀ y₀ ωp ωm α hc
    rw [isCharacteristic_iff_allOdd] at hc
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hbm
    have hsum : ∀ k : ℤ,
        sumSq (kahlerTwistASD y₀ k) bm = sumSq y₀ bm + 4 * k * (y₀ 0 - y₀ 1) + 8 * k ^ 2 := by
      intro k
      subst hm
      have heq := sumSq_sub_zero_one_eq (kahlerTwistASD y₀ k) y₀ (fun j hj => by
        simp [kahlerTwistASD, show j ≠ 0 by omega, show j ≠ 1 by omega]) m
      have h0 : kahlerTwistASD y₀ k 0 = y₀ 0 + 2 * k := by simp [kahlerTwistASD]
      have h1 : kahlerTwistASD y₀ k 1 = y₀ 1 - 2 * k := by simp [kahlerTwistASD]
      rw [h0, h1] at heq
      linarith
    have hinter : ∀ k : ℤ,
        interSq bp bm x₀ (kahlerTwistASD y₀ k) =
          interSq bp bm x₀ y₀ - 4 * k * (y₀ 0 - y₀ 1) - 8 * k ^ 2 := by
      intro k
      unfold interSq
      rw [hsum k]
      ring
    refine ⟨fun k => ?_, fun k₁ k₂ h => ?_, fun k => ?_, hinter, fun T => ?_⟩
    · rw [isCharacteristic_iff_allOdd]
      refine ⟨hc.1, fun j hj => ?_⟩
      rcases hc.2 j hj with ⟨r, hr⟩
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨r + k, ?_⟩
        simp [kahlerTwistASD, hr]
        ring
      · by_cases hj1 : j = 1
        · subst hj1
          refine ⟨r - k, ?_⟩
          simp [kahlerTwistASD, hr]
          ring
        · refine ⟨r, ?_⟩
          simp [kahlerTwistASD, hj0, hj1, hr]
    · have h0 := congr_fun h 0
      simp [kahlerTwistASD] at h0
      linarith
    · unfold kahlerPairingEqualArea
      simp only [hbm, ↓reduceIte]
      have hdot : dotN ωm (kahlerTwistASD y₀ k) bm -
          ωm 0 * kahlerTwistASD y₀ k 0 - ωm 1 * kahlerTwistASD y₀ k 1 =
          dotN ωm y₀ bm - ωm 0 * y₀ 0 - ωm 1 * y₀ 1 := by
        subst hm
        exact dotN_sub_zero_one_eq ωm (kahlerTwistASD y₀ k) y₀ (fun j hj => by
          simp [kahlerTwistASD, show j ≠ 0 by omega, show j ≠ 1 by omega]) m
      have h0 : kahlerTwistASD y₀ k 0 = y₀ 0 + 2 * k := by simp [kahlerTwistASD]
      have h1 : kahlerTwistASD y₀ k 1 = y₀ 1 - 2 * k := by simp [kahlerTwistASD]
      rw [hdot, h0, h1]
      ring
    · obtain ⟨k, hk⟩ := exists_k_kahlerTwistASD (swVirtDim4 bp bm x₀ y₀) (y₀ 0 - y₀ 1) T
      refine ⟨k, ?_⟩
      unfold swVirtDim4 at hk ⊢
      rw [hinter k]
      linarith
