import OMAReductions.R_oeis_a244041_R1
import Mathlib

/-! Lower bound for the number of digits.

With f m = 3 * (m / 4) one has 4 f(x) + 9 >= 3 x, so 4^i (f^i n + 9) >= 3^i (n + 9).
Hence f^i n is nonzero as soon as 9 * 4^i < 3^i (n + 9). With t = (4/3)^K and t^2 <= n, n >= 81,
this holds for all i < K, giving at least K = floor(log n / (2 log (4/3))) nonzero iterates. -/

namespace A244041H1

lemma key (n i : ℕ) :
    3 ^ i * (n + 9) ≤ 4 ^ i * ((fun m : ℕ => 3 * (m / 4))^[i] n + 9) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set x := (fun m : ℕ => 3 * (m / 4))^[i] n
    have h : 3 * x ≤ 4 * (3 * (x / 4)) + 9 := by omega
    calc 3 ^ (i + 1) * (n + 9) = 3 * (3 ^ i * (n + 9)) := by ring
      _ ≤ 3 * (4 ^ i * (x + 9)) := by gcongr
      _ = 4 ^ i * (3 * x + 27) := by ring
      _ ≤ 4 ^ i * (4 * (3 * (x / 4)) + 36) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 ^ (i + 1) * (3 * (x / 4) + 9) := by ring

end A244041H1

theorem OMA.solution : OMA.R_oeis_a244041_R1.H1 := by
  unfold OMA.R_oeis_a244041_R1.H1
  have ha : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set a := Real.log (4 / 3 : ℝ) with hadef
  have ha2 : a < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨4 * a, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 81] with n hn
  have hn' : (81 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  set K := ⌊Real.log n / (2 * a)⌋₊ with hK
  have hKle : (K : ℝ) ≤ Real.log n / (2 * a) := Nat.floor_le (by positivity)
  have hKlt : Real.log n / (2 * a) < K + 1 := Nat.lt_floor_add_one _
  have hl4 : 2 * Real.log 2 ≤ Real.log n := by
    have : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hK1 : 1 ≤ K := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    push_cast; linarith
  -- t = (4/3)^K, t^2 <= n
  have ht2 : (((4 : ℝ) / 3) ^ K) ^ 2 ≤ n := by
    have : Real.log ((((4 : ℝ) / 3) ^ K) ^ 2) ≤ Real.log n := by
      rw [Real.log_pow, Real.log_pow]
      have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * a)).mp hKle
      push_cast
      nlinarith
    exact (Real.log_le_log_iff (by positivity) (by linarith)).mp this
  set t : ℝ := ((4 : ℝ) / 3) ^ K with htdef
  have ht9 : 9 * t < n + 9 := by
    by_cases h : t < 9
    · linarith
    · push Not at h; nlinarith
  have hsub : Finset.range K ⊆ (Finset.range n).filter
      fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    have hz : (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0 := by
      intro h0
      have hk := A244041H1.key n i
      rw [h0] at hk
      have hk' : (3 : ℝ) ^ i * (n + 9) ≤ 4 ^ i * (0 + 9) := by exact_mod_cast hk
      have h43 : (4 : ℝ) ^ i = ((4 : ℝ) / 3) ^ i * 3 ^ i := by
        rw [← mul_pow]; norm_num
      have hle : ((4 : ℝ) / 3) ^ i ≤ t := pow_le_pow_right₀ (by norm_num) hi.le
      have hp : (0 : ℝ) < 3 ^ i := by positivity
      have : (3 : ℝ) ^ i * (n + 9) ≤ 3 ^ i * (9 * t) := by
        calc (3 : ℝ) ^ i * (n + 9) ≤ 4 ^ i * (0 + 9) := hk'
          _ = 3 ^ i * (9 * ((4 : ℝ) / 3) ^ i) := by rw [h43]; ring
          _ ≤ 3 ^ i * (9 * t) := by gcongr
      have := le_of_mul_le_mul_left this hp
      linarith
    refine ⟨?_, hz⟩
    have := OMA.R_oeis_a244041_R1.iter_le n i
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hcR : (K : ℝ) ≤ (((Finset.range n).filter fun i =>
      (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card : ℝ) := by exact_mod_cast hc
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have : Real.log n < 2 * a * (K + 1) := by
    rwa [div_lt_iff₀ (by positivity), mul_comm] at hKlt
  nlinarith
