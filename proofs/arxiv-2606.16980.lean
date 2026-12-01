import OMAStatements.S_arxiv_2606_16980

open scoped BigOperators

open OMA.S_arxiv_2606_16980

private noncomputable def signedCoordinate {n : ℕ} (i : Fin n) (u : ℝ)
    (hu : u ^ 2 = 1) : UnitSphere n :=
  ⟨fun k => if k = i then u else 0, by
    rw [Finset.sum_eq_single i]
    · simp [hu]
    · intro k _ hki
      simp [hki]
    · simp⟩

private theorem sum_mul_signedCoordinate {n : ℕ} (f : Fin n → ℝ) (i : Fin n)
    (u : ℝ) (hu : u ^ 2 = 1) :
    (∑ k, f k * (signedCoordinate i u hu).1 k) = f i * u := by
  simp [signedCoordinate, mul_ite]

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16980.main := by
  intro n hn r θ α s hr₀ _ hα₀ hθs hrs hαs a b c d h
  have hsin : 0 < Real.sin (θ s) :=
    Real.sin_pos_of_pos_of_lt_pi hθs.1 (hθs.2.trans (by linarith [Real.pi_pos]))
  have hcos : 0 < Real.cos (θ s) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθs.1, Real.pi_pos], hθs.2.trans (by linarith [Real.pi_pos])⟩
  have hweight : 0 < mixedWeight n (r s) (θ s) := by
    rw [mixedWeight, hrs, Real.sin_pi_div_two]
    positivity

  have hsign (i j : Fin n) (u v : ℝ) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) :
      Real.sin (θ s) * (a i * u) - Real.cos (θ s) * (b j * v) +
        mixedWeight n (r s) (θ s) * (d i j * u * v) = 0 := by
    have hvalue := h s (signedCoordinate i u hu) (signedCoordinate j v hv)
    simp only [sum_mul_signedCoordinate] at hvalue
    rw [← Finset.sum_mul, sum_mul_signedCoordinate] at hvalue
    simpa [normalY, normalZ, normalT, hαs, sub_eq_add_neg, neg_mul] using hvalue

  have hcoeff (i j : Fin n) : a i = 0 ∧ b j = 0 ∧ d i j = 0 := by
    have hpp := hsign i j 1 1 (by norm_num) (by norm_num)
    have hpn := hsign i j 1 (-1) (by norm_num) (by norm_num)
    have hnp := hsign i j (-1) 1 (by norm_num) (by norm_num)
    have hnn := hsign i j (-1) (-1) (by norm_num) (by norm_num)
    have ha : Real.sin (θ s) * a i = 0 := by
      linear_combination (hpp + hpn - hnp - hnn) / 4
    have hb : Real.cos (θ s) * b j = 0 := by
      linear_combination (hpn + hnn - hpp - hnp) / 4
    have hd : mixedWeight n (r s) (θ s) * d i j = 0 := by
      linear_combination (hpp + hnn - hpn - hnp) / 4
    exact ⟨(mul_eq_zero.mp ha).resolve_left hsin.ne',
      (mul_eq_zero.mp hb).resolve_left hcos.ne',
      (mul_eq_zero.mp hd).resolve_left hweight.ne'⟩

  let k : Fin n := ⟨0, zero_lt_one.trans hn⟩
  have ha : a = 0 := funext fun i => (hcoeff i k).1
  have hb : b = 0 := funext fun j => (hcoeff k j).2.1
  have hd : d = 0 := funext fun i => funext fun j => (hcoeff i j).2.2
  let e := signedCoordinate k 1 (by norm_num)
  have hc : c * Real.sin (r 0) = 0 := by
    simpa [ha, hb, hd, normalT, hα₀] using h 0 e e
  exact ⟨ha, hb, (mul_eq_zero.mp hc).resolve_right
    (Real.sin_pos_of_pos_of_lt_pi hr₀.1 hr₀.2).ne', hd⟩
