import OMAStatements.S_mo_445289
import Mathlib

namespace OMA.P_mo_445289

open Filter Finset

/-- Real Mertens function. -/
noncomputable def Mr (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, (ArithmeticFunction.moebius j : ℝ)

/-- Real summand for the trivial character. -/
noncomputable def Tr (n : ℕ) : ℝ := (-1 : ℝ) ^ (n - 1) * Mr n / n

/-- Real partial sum. -/
noncomputable def Sr (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Tr n

lemma Mr_succ (n : ℕ) : Mr (n + 1) = Mr n + (ArithmeticFunction.moebius (n + 1) : ℝ) := by
  unfold Mr
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma abs_moebius_le (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  have h2 : ((|ArithmeticFunction.moebius n| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
  simpa [Int.cast_abs] using h2

lemma abs_Mr_le (n : ℕ) : |Mr n| ≤ n := by
  induction n with
  | zero => simp [Mr]
  | succ n ih =>
    rw [Mr_succ]
    have := abs_moebius_le (n + 1)
    calc |Mr n + (ArithmeticFunction.moebius (n + 1) : ℝ)|
        ≤ |Mr n| + |(ArithmeticFunction.moebius (n + 1) : ℝ)| := abs_add_le _ _
      _ ≤ n + 1 := by linarith
      _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring

lemma abs_Tr_le (n : ℕ) : |Tr n| ≤ 1 := by
  unfold Tr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos,
    div_le_one hpos]
  exact abs_Mr_le n

lemma pair_le (j : ℕ) : |Tr (2 * j + 1) + Tr (2 * j + 2)| ≤ 1 / ((j : ℝ) + 1) := by
  have hm := abs_Mr_le (2 * j + 1)
  have hu := abs_moebius_le (2 * j + 2)
  have e1 : Tr (2 * j + 1) = Mr (2 * j + 1) / (2 * j + 1) := by
    unfold Tr
    have : 2 * j + 1 - 1 = 2 * j := by omega
    rw [this, pow_mul]
    push_cast
    simp
  have e2 : Tr (2 * j + 2) =
      -(Mr (2 * j + 1) + (ArithmeticFunction.moebius (2 * j + 2) : ℝ)) / (2 * j + 2) := by
    unfold Tr
    have : 2 * j + 2 - 1 = 2 * j + 1 := by omega
    rw [this, show 2 * j + 2 = (2 * j + 1) + 1 by omega, Mr_succ, pow_succ, pow_mul]
    push_cast
    ring
  rw [e1, e2]
  set m := Mr (2 * j + 1)
  set u := (ArithmeticFunction.moebius (2 * j + 2) : ℝ)
  have ha : (0 : ℝ) < 2 * j + 1 := by positivity
  have hb : (0 : ℝ) < 2 * j + 2 := by positivity
  have key : m / (2 * j + 1) + -(m + u) / (2 * j + 2) =
      (m - (2 * j + 1) * u) / ((2 * j + 1) * (2 * j + 2)) := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * j + 1) * (2 * j + 2)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at hm
  have h1 : |m - (2 * j + 1) * u| ≤ |m| + (2 * j + 1) * |u| := by
    calc |m - (2 * j + 1) * u| ≤ |m| + |(2 * j + 1) * u| := abs_sub _ _
      _ = |m| + (2 * j + 1) * |u| := by rw [abs_mul, abs_of_pos ha]
  have h2 : (2 * (j : ℝ) + 1) * |u| ≤ 2 * j + 1 := by nlinarith [abs_nonneg u]
  nlinarith

lemma Sr_even (k : ℕ) : |Sr (2 * k)| ≤ ∑ j ∈ range k, 1 / ((j : ℝ) + 1) := by
  induction k with
  | zero => simp [Sr]
  | succ k ih =>
    have e : Sr (2 * (k + 1)) = Sr (2 * k) + (Tr (2 * k + 1) + Tr (2 * k + 2)) := by
      unfold Sr
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
      ring
    rw [e, Finset.sum_range_succ]
    calc |Sr (2 * k) + (Tr (2 * k + 1) + Tr (2 * k + 2))|
        ≤ |Sr (2 * k)| + |Tr (2 * k + 1) + Tr (2 * k + 2)| := abs_add_le _ _
      _ ≤ _ := add_le_add ih (pair_le k)

lemma harm_le (k : ℕ) : ∑ j ∈ range k, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log k := by
  have h := harmonic_le_one_add_log k
  have e : ((harmonic k : ℚ) : ℝ) = ∑ j ∈ range k, 1 / ((j : ℝ) + 1) := by
    simp [harmonic, Rat.cast_sum]
  rw [← e]
  exact h

lemma harm_mono {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ range a, 1 / ((j : ℝ) + 1) ≤ ∑ j ∈ range b, 1 / ((j : ℝ) + 1) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun _ _ _ => by positivity)

lemma Sr_le (N : ℕ) : |Sr N| ≤ 2 + Real.log N := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · have h1 := Sr_even k
    have h2 := harm_le (2 * k)
    have h3 := harm_mono (show k ≤ 2 * k by omega)
    linarith
  · have e : Sr (2 * k + 1) = Sr (2 * k) + Tr (2 * k + 1) := by
      unfold Sr
      rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := Sr_even k
    have h2 := harm_le (2 * k + 1)
    have h3 := harm_mono (show k ≤ 2 * k + 1 by omega)
    have h4 := abs_Tr_le (2 * k + 1)
    rw [e]
    calc |Sr (2 * k) + Tr (2 * k + 1)| ≤ |Sr (2 * k)| + |Tr (2 * k + 1)| := abs_add_le _ _
      _ ≤ _ := by push_cast at h2 ⊢; linarith

lemma chi_one (a : ZMod 1) : (1 : DirichletCharacter ℂ 1) a = 1 := by
  rw [Subsingleton.elim a 1, map_one]

lemma f_eq (x : ℝ) : OMA.S_mo_445289.f x (1 : DirichletCharacter ℂ 1) = (Sr ⌊x⌋₊ : ℂ) := by
  unfold OMA.S_mo_445289.f Sr Tr
  push_cast
  refine Finset.sum_congr rfl (fun n _ => ?_)
  unfold OMA.S_mo_445289.M Mr
  simp only [chi_one, map_one, mul_one]
  push_cast
  ring

lemma norm_f_le (x : ℝ) (hx : 1 ≤ x) :
    ‖OMA.S_mo_445289.f x (1 : DirichletCharacter ℂ 1)‖ ≤ 2 + Real.log x := by
  rw [f_eq, Complex.norm_real, Real.norm_eq_abs]
  refine (Sr_le _).trans ?_
  have h0 : (0 : ℝ) < ⌊x⌋₊ := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    exact_mod_cast this
  have := Real.log_le_log h0 (Nat.floor_le (by linarith))
  linarith

end OMA.P_mo_445289

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445289.main) := by
  intro h
  obtain ⟨c, hc, hfreq⟩ := h 1 one_pos 1 DirichletCharacter.isPrimitive_one_level_one (1 / 4)
    (by norm_num)
  have hexp : (1 : ℝ) / 2 - 1 / 4 = 1 / 4 := by norm_num
  rw [hexp] at hfreq
  have hlo := (isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).def
    (show (0 : ℝ) < c / 3 by positivity)
  have htop := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop (6 / c)
  have hev : ∀ᶠ x : ℝ in atTop,
      ‖OMA.S_mo_445289.f x (1 : DirichletCharacter ℂ 1)‖ < c * x ^ ((1 : ℝ) / 4) := by
    filter_upwards [hlo, htop, eventually_ge_atTop (1 : ℝ)] with x h1 h2 h3
    have hxpos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hxpos] at h1
    have hlog : Real.log x ≤ c / 3 * x ^ ((1 : ℝ) / 4) := (le_abs_self _).trans h1
    have h2' : 2 ≤ c / 3 * x ^ ((1 : ℝ) / 4) := by
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ c / 3 by positivity)
      have e : c / 3 * (6 / c) = 2 := by field_simp; ring
      linarith
    have := OMA.P_mo_445289.norm_f_le x h3
    nlinarith
  obtain ⟨x, hx1, hx2⟩ := (hfreq.and_eventually hev).exists
  linarith
