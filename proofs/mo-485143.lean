import OMAStatements.S_mo_485143

open OMA.S_mo_485143

private def tateCubic {K : Type*} [CommRing K] (m x : K) : K :=
  x ^ 3 + (m * x + 4 * (36 * m + 793)) ^ 2

private lemma completedSquare_shift (n : ℕ) (x : ℝ) :
    completedSquare (curve n) (x + 420 * (n : ℝ) + 144) =
      4 * tateCubic (35 * (n : ℝ) + 18) x := by
  unfold completedSquare tateCubic
  simp only [curve, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat]
  ring

private lemma affine_point (n : ℕ) {H G : ℚ}
    (h : G ^ 2 = tateCubic (35 * (n : ℚ) + 18) H) :
    let E := curve n
    let x := H + 420 * (n : ℚ) + 144
    E.toAffine.Equation x (G - (E.a₁ * x + E.a₃) / 2) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  unfold tateCubic at h
  dsimp [curve]
  linear_combination h

private def cyclicCubic (m u v w : ℚ) : ℚ :=
  9 * (v ^ 2 * w + w ^ 2 * u + u ^ 2 * v) +
  4 * (v * w ^ 2 + w * u ^ 2 + u * v ^ 2) - m * u * v * w

private lemma cyclicCubic_rotate (m u v w : ℚ) :
    cyclicCubic m v w u = cyclicCubic m u v w := by
  unfold cyclicCubic
  ring

private lemma denominator_cubic {a b c n : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a / (2 * b + 3 * c) + b / (2 * c + 3 * a) + c / (2 * a + 3 * b) = n) :
    cyclicCubic (35 * n + 18) (2 * b + 3 * c) (2 * c + 3 * a) (2 * a + 3 * b) = 0 := by
  have hu : 0 < 2 * b + 3 * c := by positivity
  have hv : 0 < 2 * c + 3 * a := by positivity
  have hw : 0 < 2 * a + 3 * b := by positivity
  field_simp [hu.ne', hv.ne', hw.ne'] at h
  unfold cyclicCubic
  linear_combination 35 * h

/-- In the chart with first denominator equal to one, completing the square in the
third denominator gives a quartic with constant term sixteen. -/
private lemma tate_point {m u v w : ℚ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hvu : v ≤ u) (h : cyclicCubic m u v w = 0) :
    ∃ H G : ℚ, G ^ 2 = tateCubic m H ∧ H < -468 := by
  let t := v / u
  let s := w / u
  have ht : 0 < t := div_pos hv hu
  have hs : 0 < s := div_pos hw hu
  have ht₁ : t ≤ 1 := (div_le_one₀ hu).2 hvu
  let p := m * t - 9 * t ^ 2 - 4
  have hps : p * s = (9 + 4 * t) * s ^ 2 + t * (9 + 4 * t) := by
    dsimp only [p, t, s]
    field_simp [hu.ne']
    unfold cyclicCubic at h
    linear_combination -h
  let z := 2 * (9 + 4 * t) * s - p
  have hz : z < p := by
    have hpos : 0 < t * (9 + 4 * t) := by positivity
    have hsum : (9 + 4 * t) * s * s < p * s := by nlinarith only [hps, hpos]
    have hlt : (9 + 4 * t) * s < p := lt_of_mul_lt_mul_right hsum hs.le
    dsimp only [z]
    linarith
  have hquartic : z ^ 2 = p ^ 2 - 4 * t * (9 + 4 * t) ^ 2 := by
    dsimp only [z]
    linear_combination -4 * (9 + 4 * t) * hps
  -- The square of 4 + d*t agrees with the quartic through degree one.
  let d : ℚ := -m - 81 / 2
  let B : ℚ := -18 * m - 64
  let C : ℚ := -81 * m - 7425 / 4
  let X := (z + 4 + d * t) / t ^ 2
  have hXt : X * t ^ 2 = z + 4 + d * t := div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')
  have hX : X < -99 / 2 := by
    have ht₂ : t ^ 2 ≤ t := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left ht₁ ht.le
    apply (div_lt_iff₀ (sq_pos_of_pos ht)).2
    dsimp only [d, p] at hz ⊢
    linarith only [hz, ht₂]
  have hquadratic : (X ^ 2 - 81) * t ^ 2 - (2 * d * X + B) * t - (8 * X + C) = 0 := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 ht.ne'))
    rw [mul_zero]
    calc
      _ = (X * t ^ 2 - 4 - d * t) ^ 2 - (p ^ 2 - 4 * t * (9 + 4 * t) ^ 2) := by
        dsimp only [p, d, B, C]
        ring
      _ = 0 := by rw [show X * t ^ 2 - 4 - d * t = z by linarith only [hXt], hquartic, sub_self]
  refine ⟨8 * X - 72, 4 * (2 * (X ^ 2 - 81) * t - (2 * d * X + B)), ?_, by linarith⟩
  unfold tateCubic
  dsimp only [d, B, C] at hquadratic ⊢
  linear_combination 64 * (X ^ 2 - 81) * hquadratic

/-- The signs to the right of x isolate the second and third
roots, while the sign far to its left gives the first root. -/
private lemma tate_oval {m x : ℝ} (hm : 53 ≤ m) (hx : x < -468)
    (hxval : 0 ≤ tateCubic m x) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      tateCubic m r₁ = 0 ∧ tateCubic m r₂ = 0 ∧ tateCubic m r₃ = 0 ∧
      r₁ ≤ x ∧ x ≤ r₂ := by
  let k := 4 * (36 * m + 793)
  let d := -k / m
  let l := min (x - 1) (-m ^ 2)
  have hmpos : 0 < m := by linarith
  have hkpos : 0 < k := by dsimp [k]; linarith
  have hkbound : k < 204 * m := by dsimp [k]; linarith
  have hd : -468 < d := (lt_div_iff₀ hmpos).2 (by linarith)
  have hd0 : d < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hkpos) hmpos
  have hlx : l ≤ x := (min_le_left _ _).trans (by linarith)
  have hlsq : m ^ 2 ≤ -l := by linarith only [min_le_right (x - 1) (-m ^ 2)]
  have hlarge : 204 < m ^ 2 := by nlinarith only [hm, sq_nonneg (m - 53)]
  have hkl : k < m * (-l) :=
    hkbound.trans (by simpa only [mul_comm 204 m] using
      mul_lt_mul_of_pos_left (hlarge.trans_le hlsq) hmpos)
  have hleft : tateCubic m l < 0 := by
    change l ^ 3 + (m * l + k) ^ 2 < 0
    have hsquare : (m * l + k) ^ 2 < (m * (-l)) ^ 2 := by
      rw [← neg_sq (m * l + k)]
      apply pow_lt_pow_left₀ (by nlinarith only [hkpos]) (by nlinarith only [hkl])
      decide
    calc
      _ < l ^ 3 + (m * (-l)) ^ 2 := add_lt_add_right hsquare _
      _ ≤ 0 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hlsq) (sq_nonneg l)]
  have hmid : 0 < tateCubic m (-468) := by
    change 0 < (-468 : ℝ) ^ 3 + (m * (-468) + k) ^ 2
    have hbound : (12000 : ℝ) < -(m * (-468) + k) := by dsimp [k]; linarith
    have hsquare := pow_lt_pow_left₀ hbound (by norm_num : (0 : ℝ) ≤ 12000)
      (by decide : (2 : ℕ) ≠ 0)
    rw [neg_sq] at hsquare
    norm_num at hsquare ⊢
    linarith
  have hsep : tateCubic m d < 0 := by
    change d ^ 3 + (m * d + k) ^ 2 < 0
    have hcancel : m * d + k = 0 := by dsimp [d]; field_simp [hmpos.ne']; ring
    rw [hcancel]
    simpa using (by decide : Odd (3 : ℕ)).pow_neg hd0
  have hright : 0 < tateCubic m 0 := by
    change 0 < (0 : ℝ) ^ 3 + (m * 0 + k) ^ 2
    simpa using sq_pos_of_pos hkpos
  have hcont : Continuous (tateCubic m) := by unfold tateCubic; fun_prop
  obtain ⟨r₁, hr₁, h₁⟩ :=
    intermediate_value_Icc hlx hcont.continuousOn ⟨hleft.le, hxval⟩
  obtain ⟨r₂, hr₂, h₂⟩ :=
    intermediate_value_Icc' hd.le hcont.continuousOn ⟨hsep.le, hmid.le⟩
  obtain ⟨r₃, hr₃, h₃⟩ :=
    intermediate_value_Icc hd0.le hcont.continuousOn ⟨hsep.le, hright.le⟩
  have hr₂d : r₂ < d := lt_of_le_of_ne hr₂.2 (fun h => hsep.ne (h ▸ h₂))
  exact ⟨r₁, r₂, r₃, hr₁.2.trans_lt (hx.trans_le hr₂.1), hr₂d.trans_le hr₃.1,
    h₁, h₂, h₃, hr₁.2, hx.le.trans hr₂.1⟩

theorem OMA.solution : type_of% @OMA.S_mo_485143.main := by
  intro n hn h
  obtain ⟨a, b, c, ha, hb, hc, heq⟩ := h
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  have hc' : 0 < (c : ℚ) := by exact_mod_cast hc
  let u : ℚ := 2 * b + 3 * c
  let v : ℚ := 2 * c + 3 * a
  let w : ℚ := 2 * a + 3 * b
  let m : ℚ := 35 * n + 18
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hcubic : cyclicCubic m u v w = 0 := denominator_cubic ha' hb' hc' heq
  obtain ⟨H, G, hG, hH⟩ : ∃ H G : ℚ, G ^ 2 = tateCubic m H ∧ H < -468 := by
    by_cases hvu : v ≤ u
    · exact tate_point hu hv hw hvu hcubic
    by_cases hwv : w ≤ v
    · apply tate_point hv hw hu hwv
      rwa [cyclicCubic_rotate]
    apply tate_point hw hu hv ((le_of_not_ge hvu).trans (le_of_not_ge hwv))
    rw [cyclicCubic_rotate, cyclicCubic_rotate]
    exact hcubic
  have hm : 53 ≤ 35 * (n : ℝ) + 18 := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hGr : (G : ℝ) ^ 2 = tateCubic (35 * (n : ℝ) + 18) (H : ℝ) := by
    unfold tateCubic at hG ⊢
    dsimp only [m] at hG
    exact_mod_cast hG
  obtain ⟨r₁, r₂, r₃, h₁₂, h₂₃, h₁, h₂, h₃, h₁H, hH₂⟩ :=
    tate_oval hm (by exact_mod_cast hH) (hGr ▸ sq_nonneg (G : ℝ))
  let shift := 420 * (n : ℝ) + 144
  let x := H + 420 * (n : ℚ) + 144
  let E := curve n
  let y := G - (E.a₁ * x + E.a₃) / 2
  have hroot (r : ℝ) (hr : tateCubic (35 * (n : ℝ) + 18) r = 0) :
      completedSquare E (r + shift) = 0 := by
    change completedSquare (curve n) (r + (420 * (n : ℝ) + 144)) = 0
    rw [← add_assoc, completedSquare_shift, hr, mul_zero]
  refine ⟨x, y, r₁ + shift, r₂ + shift, r₃ + shift, affine_point n hG,
    add_lt_add_left h₁₂ _, add_lt_add_left h₂₃ _,
    hroot r₁ h₁, hroot r₂ h₂, hroot r₃ h₃, ?_, ?_⟩
  · dsimp only [x, shift]
    push_cast
    linarith only [h₁H]
  · dsimp only [x, shift]
    push_cast
    linarith only [hH₂]
