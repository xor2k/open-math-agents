import OMAStatements.S_mo_429432

open Filter OMA.S_mo_429432

namespace OMA.Mo429432

private theorem digitSum_step (a : ℕ) {b : ℕ} (hb : 0 < b) :
    digitSum a b = a / b + digitSum b (a % b) := by
  rw [digitSum.eq_def a b, dif_neg hb.ne']

private theorem digitSum_zero (a : ℕ) : digitSum a 0 = 0 := by
  rw [digitSum.eq_def a 0, dif_pos rfl]

private theorem ratio_eq (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b = (↑(a / b) : ℝ) + (↑(a % b) : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h : (b : ℝ) * (↑(a / b) : ℝ) + (↑(a % b) : ℝ) = a := by
    exact_mod_cast Nat.div_add_mod a b
  apply (div_eq_iff hb'.ne').mpr
  rw [add_mul, div_mul_cancel₀ _ hb'.ne', mul_comm (↑(a / b) : ℝ)]
  exact h.symm

private theorem ratio_le_digitSum (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ (digitSum a b : ℝ) := by
  rw [digitSum_step a hb, ratio_eq a hb, Nat.cast_add]
  apply add_le_add_right
  by_cases hr : a % b = 0
  · rw [hr, Nat.cast_zero, zero_div]
    positivity
  · have hr' : 0 < a % b := Nat.pos_of_ne_zero hr
    have hrb : a % b < b := Nat.mod_lt a hb
    have hq : 1 ≤ b / (a % b) := (Nat.le_div_iff_mul_le hr').2 (by simpa using hrb.le)
    have hd : (1 : ℝ) ≤ digitSum b (a % b) := by
      exact_mod_cast (show 1 ≤ digitSum b (a % b) by rw [digitSum_step b hr']; omega)
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    exact le_trans ((div_le_one hb').2 (by exact_mod_cast hrb.le)) hd

private theorem digitSum_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < digitSum a b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact_mod_cast (div_pos ha' hb').trans_le (ratio_le_digitSum a hb)

/-- For a proper nonzero remainder $r$, the digit sum of $b/r$ bounds $b/(b-r)$. -/
private theorem complement_le_digitSum {r b : ℕ} (hr : 0 < r) (hrb : r < b) :
    (b : ℝ) / (b - (r : ℝ)) ≤ digitSum b r := by
  have hd : (0 : ℝ) < b - (r : ℝ) := sub_pos.mpr (by exact_mod_cast hrb)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  by_cases h : r ≤ b - r
  · have hh : (r : ℝ) ≤ b - (r : ℝ) := by
      rw [← Nat.cast_sub hrb.le]
      exact_mod_cast h
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg b) hr' hh).trans (ratio_le_digitSum b hr)
  · have hlt : b - r < r := by omega
    have hd' : 0 < b - r := by omega
    have hq : b / r = 1 := (Nat.div_eq_iff hr).2 (by simp only [one_mul]; omega)
    have hm : b % r = b - r := by
      rw [Nat.mod_eq_sub_mod hrb.le, Nat.mod_eq_of_lt hlt]
    rw [digitSum_step b hr, hq, hm, Nat.cast_add, Nat.cast_one]
    have htail := ratio_le_digitSum r hd'
    rw [Nat.cast_sub hrb.le] at htail
    calc
      (b : ℝ) / (b - (r : ℝ)) = 1 + (r : ℝ) / (b - (r : ℝ)) := by
        field_simp
        ring
      _ ≤ 1 + (digitSum r (b - r) : ℝ) := add_le_add_right htail 1

/-- An orbit below an integer at least three stays strictly below it. -/
private theorem step_lt_integer {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 2 ≤ m)
    (hx : (a : ℝ) / b < (m : ℝ) + 1) :
    (a : ℝ) / b + 1 / (digitSum a b : ℝ) < (m : ℝ) + 1 := by
  have hD : (0 : ℝ) < digitSum a b := by exact_mod_cast digitSum_pos ha hb
  by_cases hlow : (a : ℝ) / b ≤ m
  · rcases lt_or_eq_of_le hlow with hlt | heq
    · have hD₁ : (1 : ℝ) ≤ digitSum a b := by
        exact_mod_cast digitSum_pos ha hb
      have hstep : 1 / (digitSum a b : ℝ) ≤ 1 := by
        simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hD₁
      linarith
    · have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
      have hstep : 1 / (digitSum a b : ℝ) < 1 := by
        simpa only [div_one] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1)
          (hm'.trans_le (heq ▸ ratio_le_digitSum a hb))
      linarith
  · have hlarge := lt_of_not_ge hlow
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hlo : m * b ≤ a := by exact_mod_cast (le_div_iff₀ hb').mp hlarge.le
    have hhi : a < (m + 1) * b := by exact_mod_cast (div_lt_iff₀ hb').mp hx
    have hq : a / b = m := le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).2 hhi))
      ((Nat.le_div_iff_mul_le hb).2 hlo)
    have hrep := ratio_eq a hb
    rw [hq] at hrep
    have hr : 0 < a % b := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div, add_zero] at hrep
      exact hlarge.ne hrep.symm
    have hrb := Nat.mod_lt a hb
    have hbound := complement_le_digitSum hr hrb
    have hstrict : (b : ℝ) / (b - (↑(a % b) : ℝ)) < digitSum a b := by
      rw [digitSum_step a hb, hq, Nat.cast_add]
      have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      linarith only [hm', hbound]
    have hgap : (m : ℝ) + 1 - (a : ℝ) / b = (b - (↑(a % b) : ℝ)) / b := by
      rw [sub_div, div_self hb'.ne']
      linarith only [hrep]
    have hstep : 1 / (digitSum a b : ℝ) < (m : ℝ) + 1 - (a : ℝ) / b := by
      apply (one_div_lt hD (sub_pos.mpr hx)).2
      simpa only [hgap, one_div_div] using hstrict
    linarith only [hstep]

private theorem orbit_converges {x : ℕ → ℝ} (hx : IsOrbit x) :
    ∃ l : ℝ, Tendsto x atTop (nhds l) := by
  have hmono : Monotone x := monotone_nat_of_le_succ fun n => by
    obtain ⟨a, b, ha, hb, _, hs⟩ := hx n
    rw [hs]
    have hD : (0 : ℝ) < digitSum a b := by exact_mod_cast digitSum_pos ha hb
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (x 0) 2)
  have hm₂ : 2 ≤ m := by
    exact_mod_cast (le_max_right (x 0) 2).trans hm.le
  have hbounded : ∀ n, x n < (m : ℝ) + 1 := by
    intro n
    induction n with
    | zero =>
      have h₀ := (le_max_left (x 0) 2).trans_lt hm
      linarith only [h₀]
    | succ n ih =>
      obtain ⟨a, b, ha, hb, hratio, hs⟩ := hx n
      rw [hs, hratio]
      exact step_lt_integer ha hb hm₂ (hratio ▸ ih)
  exact ⟨_, tendsto_atTop_ciSup hmono ⟨(m : ℝ) + 1, by
    rintro _ ⟨n, rfl⟩
    exact (hbounded n).le⟩⟩

private theorem digitSum_pred (d : ℕ) (hd : 2 ≤ d) : digitSum d (d - 1) = d := by
  by_cases he : d = 2
  · subst d
    rw [digitSum_step 2 (by decide : 0 < 2 - 1)]
    norm_num [digitSum_zero]
  · have hp : 0 < d - 1 := by omega
    have hs : d - (d - 1) = 1 := by omega
    have hlt : 1 < d - 1 := by omega
    rw [digitSum_step d hp, Nat.div_eq_sub_div hp (by omega),
      Nat.mod_eq_sub_mod (by omega : d - 1 ≤ d), hs,
      Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt,
      digitSum_step (d - 1) (by decide : 0 < 1), Nat.div_one, Nat.mod_one, digitSum_zero]
    omega

private theorem digitSum_below_integer (m d : ℕ) (hd : 2 ≤ d) :
    digitSum (m * d + (d - 1)) d = m + d := by
  have hp : 0 < d := by omega
  have hlt : d - 1 < d := by omega
  have hq : (m * d + (d - 1)) / d = m := by
    rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, zero_add]
  rw [digitSum_step _ hp, hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt, digitSum_pred d hd]

/-- At distance (1/(mt)) below (m+1), one step replaces (t) by (t(t+1)). -/
private theorem integer_limit (m : ℕ) (hm : 1 ≤ m) :
    ∃ x : ℕ → ℝ, IsOrbit x ∧ Tendsto x atTop (nhds ((m + 1 : ℕ) : ℝ)) := by
  let t : ℕ → ℕ := Nat.rec 2 (fun _ s => s * (s + 1))
  have ht_step (n : ℕ) : t (n + 1) = t n * (t n + 1) := rfl
  have ht (n : ℕ) : n + 2 ≤ t n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ht_step]
      calc
        n + 1 + 2 ≤ t n + 1 := by omega
        _ ≤ t n * (t n + 1) := by
          simpa only [one_mul] using Nat.mul_le_mul_right (t n + 1) (show 1 ≤ t n by omega)
  let d (n : ℕ) := m * t n
  have hd (n : ℕ) : n + 2 ≤ d n := by
    exact (ht n).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (t n) hm)
  let x (n : ℕ) : ℝ := ((m + 1 : ℕ) : ℝ) - 1 / (d n : ℝ)
  refine ⟨x, ?_, ?_⟩
  · intro n
    have hd₂ : 2 ≤ d n := by have := hd n; omega
    have hdpos : 0 < d n := by omega
    have hd' : (0 : ℝ) < d n := by exact_mod_cast hdpos
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have htpos : 0 < t n := by
      have := ht n
      omega
    have ht' : (0 : ℝ) < Nat.cast (t n) := Nat.cast_pos.mpr htpos
    refine ⟨m * d n + (d n - 1), d n, by omega, hdpos, ?_, ?_⟩
    · simp only [x, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d n),
        Nat.cast_one]
      field_simp
      ring
    · rw [digitSum_below_integer m (d n) hd₂]
      have hstep : 1 / (d n : ℝ) - 1 / ((m : ℝ) + d n) = 1 / (d (n + 1) : ℝ) := by
        simp only [d, ht_step, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hsum : 0 < (m : ℝ) + (m : ℝ) * Nat.cast (t n) := by positivity
        field_simp
        ring
      dsimp only [x]
      rw [Nat.cast_add m (d n)]
      linarith only [hstep]
  · have hden : Tendsto d atTop atTop := tendsto_atTop_mono hd (tendsto_add_atTop_nat 2)
    have hgap := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hden
    simpa only [x, Function.comp_def, sub_zero] using hgap.const_sub (((m + 1 : ℕ) : ℝ))

end OMA.Mo429432

theorem OMA.solution : type_of% @OMA.S_mo_429432.main := by
  refine ⟨fun _ hx => Mo429432.orbit_converges hx, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  exact Mo429432.integer_limit m (by omega)
