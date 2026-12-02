import OMAStatements.S_mo_304817

open scoped BigOperators
open OMA.S_mo_304817

private lemma nonneg_of_rounding {u : ℝ} {a : ℤ}
    (hu : 0 ≤ u) (ha : |u - (a : ℝ)| ≤ 1 / 2) : 0 ≤ a := by
  have h : (-1 : ℤ) ≤ 2 * a := by
    exact_mod_cast (show (-1 : ℝ) ≤ 2 * (a : ℝ) by
      linarith [(abs_le.mp ha).2])
  omega

private lemma rounding_difference {u : ℝ} {a c : ℤ}
    (ha : |u - (a : ℝ)| ≤ 1 / 2) (hc : |4 * u - (c : ℝ)| ≤ 1 / 2) :
    -2 ≤ c - 4 * a ∧ c - 4 * a ≤ 2 := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  have h₁ : (-5 : ℤ) ≤ 2 * (c - 4 * a) := by
    exact_mod_cast (show (-5 : ℝ) ≤ 2 * ((c : ℝ) - 4 * (a : ℝ)) by linarith)
  have h₂ : 2 * (c - 4 * a) ≤ (5 : ℤ) := by
    exact_mod_cast (show 2 * ((c : ℝ) - 4 * (a : ℝ)) ≤ 5 by linarith)
  omega

/-- Rounded triples in the ball have strictly smaller squared score than `(1, 0, 3)`. -/
private lemma rounded_triple_bound (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hac : -2 ≤ c - 4 * a ∧ c - 4 * a ≤ 2)
    (hbc : -2 ≤ c - 4 * b ∧ c - 4 * b ≤ 2)
    (hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2) (hball : a ^ 2 + b ^ 2 + c ^ 2 ≤ 10) :
    10 * (a + b + 4 * c) ^ 2 < 169 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hc₃ : c ≤ 3 := by
    by_contra! h
    have h' : 4 ≤ c := by omega
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (c - 4)]
  have ha₁ : a ≤ 1 := by omega
  have hb₁ : b ≤ 1 := by omega
  have hc₂ : c ≤ 2 := by
    by_contra! h
    have hce : c = 3 := by omega
    have hae : a = 1 := by omega
    have hbe : b = 1 := by omega
    norm_num [hae, hbe, hce] at hball
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals norm_num at hac
  all_goals norm_num at hbc
  all_goals norm_num at hpos
  all_goals norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro h
  let d : ℝ := Real.sqrt 18
  have hd : 0 < d := Real.sqrt_pos.2 (by norm_num)
  have hd_sq : d ^ 2 = 18 := Real.sq_sqrt (by norm_num)
  let x : Fin 3 → ℝ := ![1 / d, 1 / d, 4 / d]
  have hx : (∑ i, x i ^ 2) = 1 := by
    rw [Fin.sum_univ_three]
    change (1 / d) ^ 2 + (1 / d) ^ 2 + (4 / d) ^ 2 = 1
    simp only [div_pow, hd_sq]
    norm_num
  let r : ℝ := Real.sqrt 10
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr_sq : r ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  let z : Fin 3 → ℤ := ![1, 0, 3]
  have norm_triple (v : Fin 3 → ℤ) : normSq v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [normSq, Fin.sum_univ_three]
  have hz_norm : normSq z = 10 := by
    rw [norm_triple]
    decide
  have hz_adm : admissible r z := by
    rw [admissible, hz_norm, hr_sq]
    norm_num
  obtain ⟨y, hy, hy_max, t, ht, hround⟩ := h 3 x r hx hr ⟨z, hz_adm⟩
  let a := y 0
  let b := y 1
  let c := y 2
  let u := t / d
  have hu : 0 ≤ u := div_nonneg ht hd.le
  have htu : t * (1 / d) = u := by
    dsimp [u]
    ring
  have htu₄ : t * (4 / d) = 4 * u := by
    dsimp [u]
    ring
  have ha : |u - (a : ℝ)| ≤ 1 / 2 := by
    have hh := hround 0
    change |t * (1 / d) - (a : ℝ)| ≤ 1 / 2 at hh
    rwa [htu] at hh
  have hb : |u - (b : ℝ)| ≤ 1 / 2 := by
    have hh := hround 1
    change |t * (1 / d) - (b : ℝ)| ≤ 1 / 2 at hh
    rwa [htu] at hh
  have hc : |4 * u - (c : ℝ)| ≤ 1 / 2 := by
    have hh := hround 2
    change |t * (4 / d) - (c : ℝ)| ≤ 1 / 2 at hh
    rwa [htu₄] at hh
  have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
    simpa only [norm_triple] using hy.1
  have hball : a ^ 2 + b ^ 2 + c ^ 2 ≤ 10 := by
    have hh := hy.2
    rw [hr_sq, norm_triple] at hh
    exact_mod_cast hh
  have hstrict := rounded_triple_bound a b c (nonneg_of_rounding hu ha)
    (nonneg_of_rounding hu hb) (nonneg_of_rounding (by positivity : 0 ≤ 4 * u) hc)
    (rounding_difference ha hc) (rounding_difference hb hc) hpos hball
  have hscore (v : Fin 3 → ℤ) :
      score x v = ((v 0 : ℝ) + v 1 + 4 * v 2) / (d * Real.sqrt (normSq v : ℝ)) := by
    rw [score, Fin.sum_univ_three, ← div_div]
    change ((1 / d) * (v 0 : ℝ) + (1 / d) * v 1 + (4 / d) * v 2) /
        Real.sqrt (normSq v : ℝ) = _
    congr 1
    ring
  have hmax := hy_max z hz_adm
  have hz_num : (z 0 : ℝ) + z 1 + 4 * z 2 = 13 := by
    change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + 4 * ((3 : ℤ) : ℝ) = 13
    norm_num
  rw [hscore, hscore, hz_norm, hz_num] at hmax
  change 13 / (d * r) ≤ ((a : ℝ) + b + 4 * c) / (d * Real.sqrt (normSq y : ℝ)) at hmax
  have hq : 0 < (normSq y : ℝ) := by exact_mod_cast hy.1
  have hs : 0 < Real.sqrt (normSq y : ℝ) := Real.sqrt_pos.2 hq
  have hcross := (div_le_div_iff₀ (mul_pos hd hr) (mul_pos hd hs)).mp hmax
  have hlinear : 13 * Real.sqrt (normSq y : ℝ) ≤ ((a : ℝ) + b + 4 * c) * r := by
    apply (mul_le_mul_iff_right₀ hd).mp
    convert hcross using 1 <;> ring
  have hsquare := pow_le_pow_left₀ (by positivity) hlinear 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hq.le, hr_sq] at hsquare
  rw [norm_triple] at hsquare
  have hweak : 169 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 10 * (a + b + 4 * c) ^ 2 := by
    exact_mod_cast (show (169 : ℝ) * (↑(a ^ 2 + b ^ 2 + c ^ 2) : ℝ) ≤
      10 * ((a : ℝ) + b + 4 * c) ^ 2 by
        change (169 : ℝ) * (↑(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) : ℝ) ≤
          10 * ((a : ℝ) + b + 4 * c) ^ 2
        linarith only [hsquare])
  exact (not_lt_of_ge hweak) hstrict
