import OMAStatements.S_mo_304817
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro h
  let x : Fin 3 → ℝ := ![139/159, -62/159, 46/159]
  have hx : (∑ i, x i ^ 2) = 1 := by
    simp [x, Fin.sum_univ_three]; norm_num
  have hr : (0:ℝ) < Real.sqrt 3 := by positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let y0 : Fin 3 → ℤ := ![1, -1, 1]
  have hy0 : OMA.S_mo_304817.admissible (Real.sqrt 3) y0 := by
    refine ⟨?_, ?_⟩
    · simp [OMA.S_mo_304817.normSq, y0, Fin.sum_univ_three]
    · simp [OMA.S_mo_304817.normSq, y0, Fin.sum_univ_three, h3]
  obtain ⟨y, ⟨hy1, hy2⟩, hmax, t, ht0, ht⟩ := h 3 x (Real.sqrt 3) hx hr ⟨y0, hy0⟩
  have hs0 := hmax y0 hy0
  have hN : OMA.S_mo_304817.normSq y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [OMA.S_mo_304817.normSq, Fin.sum_univ_three]
  have hN3 : OMA.S_mo_304817.normSq y ≤ 3 := by
    have : ((OMA.S_mo_304817.normSq y : ℤ) : ℝ) ≤ 3 := by rw [← h3]; exact hy2
    exact_mod_cast this
  rw [hN] at hy1 hN3
  have ha : y 0 ≤ 1 ∧ -1 ≤ y 0 := ⟨by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)], by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]⟩
  have hb : y 1 ≤ 1 ∧ -1 ≤ y 1 := ⟨by nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)], by nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]⟩
  have hc : y 2 ≤ 1 ∧ -1 ≤ y 2 := ⟨by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0)], by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0)]⟩
  have t0 : |t * (139/159) - ((y 0 : ℤ) : ℝ)| ≤ 1/2 := by simpa [x] using ht 0
  have t1 : |t * (-62/159) - ((y 1 : ℤ) : ℝ)| ≤ 1/2 := by simpa [x] using ht 1
  have t2 : |t * (46/159) - ((y 2 : ℤ) : ℝ)| ≤ 1/2 := by simpa [x] using ht 2
  unfold OMA.S_mo_304817.score at hs0
  simp only [OMA.S_mo_304817.normSq, Fin.sum_univ_three] at hs0
  clear ht hmax hy2 hN
  generalize y 0 = a at *
  generalize y 1 = b at *
  generalize y 2 = c at *
  have e1 : x 0 * ((y0 0 : ℤ) : ℝ) + x 1 * ((y0 1 : ℤ) : ℝ) + x 2 * ((y0 2 : ℤ) : ℝ) = 247 / 159 := by
    simp [x, y0]; norm_num
  have e2 : ((y0 0 ^ 2 + y0 1 ^ 2 + y0 2 ^ 2 : ℤ) : ℝ) = 3 := by simp [y0]
  have e3 : x 0 * (a : ℝ) + x 1 * (b : ℝ) + x 2 * (c : ℝ) = (139 * a - 62 * b + 46 * c : ℤ) / 159 := by
    simp [x]; ring
  rw [e1, e2, e3] at hs0
  generalize hm : 139 * a - 62 * b + 46 * c = m at hs0
  have hNpos : (0:ℝ) < ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℝ) := by exact_mod_cast hy1
  have hsq := Real.sqrt_pos.2 hNpos
  rw [div_le_div_iff₀ hr hsq] at hs0
  have hmpos : (0:ℝ) < m := by
    by_contra hh
    push Not at hh
    have : (m:ℝ) / 159 * √3 ≤ 0 := by
      have : (m:ℝ) / 159 ≤ 0 := by linarith
      nlinarith
    have : 0 < 247 / 159 * √(((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℝ)) := by positivity
    linarith
  have hsq2 : (247:ℝ) ^ 2 * ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℝ) ≤ 3 * (m:ℝ) ^ 2 := by
    have h1 : (247 / 159 * √(((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℝ))) ^ 2 ≤ ((m:ℝ) / 159 * √3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs0 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hNpos.le, h3] at h1
    nlinarith
  have hsq3 : 247 ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 * m ^ 2 := by exact_mod_cast hsq2
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  subst hm
  rw [abs_le] at t0 t1 t2
  obtain ⟨u0, u1⟩ := t0
  obtain ⟨v0, v1⟩ := t1
  obtain ⟨w0, w1⟩ := t2
  interval_cases a <;> interval_cases b <;> interval_cases c <;> (try norm_num at hsq3 hy1) <;> (push_cast at u0 u1 v0 v1 w0 w1; linarith)
