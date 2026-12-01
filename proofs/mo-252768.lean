import OMAStatements.S_mo_252768

open OMA.S_mo_252768

private lemma height_nonneg (d : ℝ) : 0 ≤ height d := Real.sqrt_nonneg _

private lemma height_sq {d : ℝ} (hd₀ : 0 ≤ d) (hd₂ : d ≤ 2) :
    height d ^ 2 = 1 - d ^ 2 / 4 := by
  apply Real.sq_sqrt
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd₂) (show 0 ≤ 2 + d by linarith)]

theorem OMA.solution : type_of% @OMA.S_mo_252768.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd₀ hd₂ x y
    constructor
    · rintro ⟨h₁, h₂, hy⟩
      have hfactor : d * (2 * x - d) = 0 := by
        nlinarith only [h₁, h₂]
      have hx : x = d / 2 := by
        have hlinear := (mul_eq_zero.mp hfactor).resolve_left hd₀.ne'
        linarith
      refine ⟨hx, ?_⟩
      have hy_sq : y ^ 2 = 1 - d ^ 2 / 4 := by
        rw [hx] at h₁
        nlinarith only [h₁]
      rw [height, ← hy_sq, Real.sqrt_sq hy]
    · rintro ⟨rfl, rfl⟩
      have hs := height_sq hd₀.le hd₂
      exact ⟨by nlinarith only [hs], by nlinarith only [hs], height_nonneg d⟩
  · -- Bound the sum of the two heights away from zero before rationalizing.
    intro d hd₀ hd₂
    let m : ℝ := (d + 2) / 2
    have hm₀ : 0 < m := by dsimp [m]; linarith
    have hm₂ : m < 2 := by dsimp [m]; linarith
    have hm_pos : 0 < height m := by
      apply Real.sqrt_pos.2
      nlinarith only [mul_pos (sub_pos.mpr hm₂) (show 0 < 2 + m by linarith)]
    refine ⟨(2 - d) / 2, 1 / height m, by linarith, by positivity, ?_⟩
    intro a b ha₀ ha₂ hb₀ hb₂ ha _
    have ham : a ≤ m := by
      dsimp [m]
      linarith [(abs_lt.mp ha).2]
    have hma : height m ≤ height a := by
      apply Real.sqrt_le_sqrt
      nlinarith only [mul_nonneg (sub_nonneg.mpr ham) (show 0 ≤ m + a by positivity)]
    have hsum : height m ≤ height a + height b := by linarith [height_nonneg b]
    have hab : |a + b| ≤ 4 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm_pos]
    calc
      |height a - height b| * height m ≤
          |height a - height b| * (height a + height b) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |height a ^ 2 - height b ^ 2| := by
        rw [← abs_of_nonneg (add_nonneg (height_nonneg a) (height_nonneg b)),
          ← abs_mul]
        congr 1
        ring
      _ = |a - b| * (|a + b| / 4) := by
        rw [height_sq ha₀.le ha₂, height_sq hb₀.le hb₂]
        rw [show (1 - a ^ 2 / 4) - (1 - b ^ 2 / 4) =
          -((a - b) * ((a + b) / 4)) by ring]
        simp [abs_mul, abs_div]
      _ ≤ |a - b| := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (show |a + b| / 4 ≤ 1 by linarith) (abs_nonneg (a - b))
  · -- With a = 2 - t, the squared height is t - t²/4, while the squared error is C²t².
    intro r C hr hC
    let t : ℝ := min 1 (min (r / 2) (1 / (4 * (C + 1) ^ 2)))
    have hden : 0 < 4 * (C + 1) ^ 2 := by positivity
    have ht : 0 < t := by
      dsimp [t]
      exact lt_min (by norm_num) (lt_min (by positivity) (one_div_pos.mpr hden))
    have ht₁ : t ≤ 1 := min_le_left _ _
    have htr : t < r := (min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))
    have ht_bound : t ≤ 1 / (4 * (C + 1) ^ 2) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hscale := (le_div_iff₀ hden).mp ht_bound
    have hCt : C ^ 2 * t ≤ 1 / 4 := by
      nlinarith only [hscale, mul_nonneg (show 0 ≤ 2 * C + 1 by linarith) ht.le]
    have herror : (C * t) ^ 2 ≤ t / 4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hCt ht.le]
    have ha₀ : 0 < 2 - t := by linarith
    have ha₂ : 2 - t < 2 := by linarith
    have hheight : t / 2 ≤ height (2 - t) ^ 2 := by
      nlinarith only [height_sq ha₀.le ha₂.le,
        mul_nonneg ht.le (show 0 ≤ 2 - t by linarith)]
    have hgap : C * t < height (2 - t) := by
      apply lt_of_pow_lt_pow_left₀ 2 (height_nonneg _)
      linarith
    have hdist : |2 - t - 2| = t := by
      rw [show 2 - t - 2 = -t by ring, abs_neg, abs_of_nonneg ht.le]
    have htangent : height 2 = 0 := by norm_num [height]
    refine ⟨2 - t, ha₀, ha₂, by rwa [hdist], ?_⟩
    rwa [hdist, htangent, sub_zero, abs_of_nonneg (height_nonneg _)]
  · -- Dan Piponi's stepwise sensitivity observation gives a product of bounds.
    intro f g A B hAB hf hg x y
    calc
      |g (f x) - g (f y)| ≤ B * |f x - f y| := hg (f x) (f y)
      _ ≤ B * (A * |x - y|) := mul_le_mul_of_nonneg_left (hf x y) hAB.2
      _ = (B * A) * |x - y| := (mul_assoc _ _ _).symm
