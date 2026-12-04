import OMAStatements.S_mo_339085

open OMA.S_mo_339085

private lemma mo339085_cancel_two {T z : ℤ} (hT : ¬ (2 : ℤ) ∣ T)
    (h : T ∣ 2 * z) : T ∣ z := by
  have hp : T = 2 * (T / 2) + 1 := by omega
  obtain ⟨k, hk⟩ := h
  refine ⟨z - (T / 2) * k, ?_⟩
  linear_combination -z * hp - (T / 2) * hk

private lemma mo339085_dvd_abs (d : ℤ) : d ∣ |d| := by
  rcases le_or_gt 0 d with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    exact dvd_neg.mpr (dvd_refl d)

private lemma mo339085_abs_dvd (d : ℤ) : |d| ∣ d := by
  rcases le_or_gt 0 d with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    exact neg_dvd.mpr (dvd_refl d)

private lemma mo339085_even (m n : ℤ) (hd : m ^ 2 - n ≠ 0) :
    let a : ℤ := |m ^ 2 - n|
    IsGreatest {T : ℤ | 0 < T ∧ ∃ x : ℤ,
        T ∣ (x ^ 2 - n) ∧ T ∣ (2 * x + 2 * m)}
      (if 2 ∣ a then a else 2 * a) := by
  let d : ℤ := m ^ 2 - n
  let a : ℤ := |d|
  change IsGreatest _ (if 2 ∣ a then a else 2 * a)
  have ha : 0 < a := abs_pos.mpr hd
  have hda : a ∣ d := mo339085_abs_dvd d
  have had : d ∣ a := mo339085_dvd_abs d
  constructor
  · by_cases he : (2 : ℤ) ∣ a
    · rw [if_pos he]
      refine ⟨ha, -m, ?_, ?_⟩
      · have heq : (-m) ^ 2 - n = d := by dsimp [d]; ring
        rw [heq]
        exact hda
      · rw [show 2 * (-m) + 2 * m = (0 : ℤ) by ring]
        exact dvd_zero a
    · rw [if_neg he]
      have hdodd : ¬ (2 : ℤ) ∣ d := fun h => he (h.trans had)
      have hdcoef : (2 : ℤ) ∣ d - 2 * m + 1 := by omega
      obtain ⟨k, hk⟩ := hdcoef
      obtain ⟨s, hs⟩ := hda
      refine ⟨by omega, d - m, ?_, ?_⟩
      · refine ⟨s * k, ?_⟩
        calc
          (d - m) ^ 2 - n = d * (d - 2 * m + 1) := by dsimp [d]; ring
          _ = (2 * a) * (s * k) := by rw [hk, hs]; ring
      · refine ⟨s, ?_⟩
        linear_combination 2 * hs
  · intro T hT
    obtain ⟨hpos, x, hx, hy⟩ := hT
    have hy' : T ∣ 2 * (x + m) := by
      rw [mul_add]
      exact hy
    have aux (s : ℤ) (hs : s ∣ x + m) (hsx : s ∣ x ^ 2 - n) : s ∣ d := by
      have hh : s ∣ (x + m) * (x - m) := dvd_mul_of_dvd_left hs _
      have heq : x ^ 2 - n - (x + m) * (x - m) = d := by dsimp [d]; ring
      rw [← heq]
      exact dvd_sub hsx hh
    by_cases hTe : (2 : ℤ) ∣ T
    · obtain ⟨s, hs⟩ := hTe
      have hys : s ∣ x + m := by
        obtain ⟨k, hk⟩ := hy'
        have hh : 2 * (x + m) = 2 * (s * k) := by rw [hk, hs]; ring
        exact ⟨k, by omega⟩
      have hsT : s ∣ T := ⟨2, by rw [hs]; ring⟩
      have hsa := (aux s hys (hsT.trans hx)).trans had
      by_cases he : (2 : ℤ) ∣ a
      · rw [if_pos he]
        apply Int.le_of_dvd ha
        by_cases hse : (2 : ℤ) ∣ s
        · have hp : (2 : ℤ) ∣ x - m := by
            have hh := hse.trans hys
            omega
          obtain ⟨j, hj⟩ := hys
          obtain ⟨k, hk⟩ := hp
          have hh : T ∣ (x + m) * (x - m) := ⟨j * k, by rw [hj, hk, hs]; ring⟩
          apply dvd_trans _ had
          have heq : x ^ 2 - n - (x + m) * (x - m) = d := by dsimp [d]; ring
          rw [← heq]
          exact dvd_sub hx hh
        · obtain ⟨j, hj⟩ := he
          have hdj : s ∣ j := mo339085_cancel_two hse (by simpa only [hj] using hsa)
          obtain ⟨k, hk⟩ := hdj
          exact ⟨k, by rw [hj, hk, hs]; ring⟩
      · rw [if_neg he]
        apply Int.le_of_dvd (by omega)
        obtain ⟨k, hk⟩ := hsa
        exact ⟨k, by rw [hk, hs]; ring⟩
    · have hTa := (aux T (mo339085_cancel_two hTe hy') hx).trans had
      have hle := Int.le_of_dvd ha hTa
      split_ifs <;> omega

private lemma mo339085_odd (M n : ℤ) (hM : ¬ (2 : ℤ) ∣ M)
    (hd : M ^ 2 - 4 * n ≠ 0) :
    IsGreatest {T : ℤ | 0 < T ∧ ∃ x : ℤ,
        T ∣ (x ^ 2 - n) ∧ T ∣ (2 * x + M)} |M ^ 2 - 4 * n| := by
  let d : ℤ := M ^ 2 - 4 * n
  let a : ℤ := |d|
  change IsGreatest _ a
  have ha : 0 < a := abs_pos.mpr hd
  have hda : a ∣ d := mo339085_abs_dvd d
  have had : d ∣ a := mo339085_dvd_abs d
  have hodd : ¬ (2 : ℤ) ∣ a := by
    intro he
    have hde := he.trans hda
    obtain ⟨j, hj⟩ : ∃ j : ℤ, M = 2 * j + 1 := ⟨M / 2, by omega⟩
    have hh : d = 2 * (2 * j ^ 2 + 2 * j - 2 * n) + 1 := by
      dsimp [d]
      rw [hj]
      ring
    omega
  have hprod {T x : ℤ} (h : T ∣ 2 * x + M) :
      T ∣ (2 * x + M) * (2 * x - M) := dvd_mul_of_dvd_left h _
  constructor
  · let x : ℤ := (a - M) / 2
    have hx : 2 * x + M = a := by dsimp [x]; omega
    have hxlin : a ∣ 2 * x + M := by rw [hx]
    have hfour : a ∣ 2 * (2 * (x ^ 2 - n)) := by
      have heq : (2 * x + M) * (2 * x - M) + d = 2 * (2 * (x ^ 2 - n)) := by
        dsimp only [d]
        ring
      rw [← heq]
      exact dvd_add (hprod hxlin) hda
    exact ⟨ha, x, mo339085_cancel_two hodd (mo339085_cancel_two hodd hfour), hxlin⟩
  · intro T hT
    obtain ⟨hpos, x, hx, hy⟩ := hT
    have hfour : T ∣ 4 * (x ^ 2 - n) := dvd_mul_of_dvd_right hx _
    have hTd : T ∣ d := by
      have heq : 4 * (x ^ 2 - n) - (2 * x + M) * (2 * x - M) = d := by
        dsimp only [d]
        ring
      rw [← heq]
      exact dvd_sub hfour (hprod hy)
    exact Int.le_of_dvd ha (hTd.trans had)

private lemma mo339085_ne_zero {r t M : ℤ} (hr : 1 < r) (hc : IsCoprime r M) :
    M ^ 2 - 4 * (r * t) ≠ 0 := by
  intro h
  obtain ⟨a, b, hab⟩ := hc
  have hm : M ^ 2 = r * (4 * t) := by linear_combination h
  have hdiv : r ∣ (1 : ℤ) := by
    refine ⟨a * (r * a + 2 * M * b) + 4 * t * b ^ 2, ?_⟩
    linear_combination -(a * r + b * M + 1) * hab + b ^ 2 * hm
  exact (not_le_of_gt hr) (Int.le_of_dvd (by decide) hdiv)

theorem OMA.solution : type_of% @OMA.S_mo_339085.main := by
  intro ε c C hε hc hcC
  let p : ℝ := 1 / 4 + ε
  have hp : 0 < p := by dsimp [p]; linarith
  let q : ℝ := 2 / c
  have hq : 0 < q := div_pos (by norm_num) hc
  refine ⟨q ^ p⁻¹, Real.rpow_pos_of_pos hq _, ?_⟩
  intro K hK
  dsimp only
  intro r t M hrt hrM htM hr ht hM
  have hpower := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) hK hp.le
  rw [← Real.rpow_mul hq.le, inv_mul_cancel₀ hp.ne', Real.rpow_one] at hpower
  have hqmul : c * q = 2 := by dsimp [q]; field_simp
  have hrbound : 2 ≤ (r : ℝ) := by
    rw [← hqmul]
    exact (mul_le_mul_of_nonneg_left hpower hc.le).trans hr.1
  have hrgt : (1 : ℤ) < r := by
    have hh : (1 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast hh
  have hne := mo339085_ne_zero (t := t) hrgt hrM
  by_cases hm : (2 : ℤ) ∣ M
  · rw [if_pos hm]
    have hM' : M = 2 * (M / 2) := by omega
    have hne' : (M / 2) ^ 2 - r * t ≠ 0 := by
      intro hh
      apply hne
      calc
        M ^ 2 - 4 * (r * t) = 4 * ((M / 2) ^ 2 - r * t) := by
          linear_combination (M + 2 * (M / 2)) * hM'
        _ = 0 := by rw [hh]; ring
    simpa only [← hM'] using mo339085_even (M / 2) (r * t) hne'
  · rw [if_neg hm]
    simpa only [mul_assoc] using mo339085_odd M (r * t) hm hne
