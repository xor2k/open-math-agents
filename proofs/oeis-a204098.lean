import OMAStatements.S_oeis_a204098

open OMA.S_oeis_a204098

namespace OMA.S_oeis_a204098

lemma heron_identity (p a b : ℚ) :
    (a + b + p) * (-a + b + p) * (a - b + p) * (a + b - p) =
      4 * (p * a)^2 - (a^2 - b^2 + p^2)^2 := by
  ring

lemma triangle_inequalities_of_heron (p a b : ℚ) (hp : 0 < p) (ha : 0 < a)
    (hb : 0 < b)
    (h : (a + b + p) * (-a + b + p) * (a - b + p) * (a + b - p) = 16) :
    a + b > p ∧ p + a > b ∧ p + b > a := by
  have hs : 0 ≤ a + b + p := by positivity
  have hnonpos (l m r : ℚ) (hl : 0 ≤ l) (hm : 0 ≤ m) (hr : r ≤ 0) :
      (a + b + p) * l * m * r ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hs hl) hm) hr
  constructor
  · by_contra! hle
    have hh := hnonpos (-a + b + p) (a - b + p) (a + b - p)
      (by linarith) (by linarith) (by linarith)
    linarith only [h, hh]
  · constructor
    · by_contra! hle
      have hh := hnonpos (-a + b + p) (a + b - p) (a - b + p)
        (by linarith) (by linarith) (by linarith)
      nlinarith only [h, hh]
    · by_contra! hle
      have hh := hnonpos (a - b + p) (a + b - p) (-a + b + p)
        (by linarith) (by linarith) (by linarith)
      nlinarith only [h, hh]

lemma scaled_triangle_iff (n : ℕ) (hn : 0 < n) :
    HasTriangle n ↔
      ∃ u v d : ℚ, 0 < u ∧ 0 < v ∧
        u^2 = d^2 + 4 ∧ v^2 = (d - (n : ℚ)^2)^2 + 4 := by
  let p : ℚ := n
  have hp : 0 < p := by
    dsimp [p]
    exact_mod_cast hn
  change HasTriangle n ↔
    ∃ u v d : ℚ, 0 < u ∧ 0 < v ∧ u^2 = d^2 + 4 ∧ v^2 = (d - p^2)^2 + 4
  unfold HasTriangle
  change (∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a + b > p ∧ p + a > b ∧ p + b > a ∧
    (a + b + p) * (-a + b + p) * (a - b + p) * (a + b - p) = 16) ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, _, _, _, h⟩
    rw [heron_identity] at h
    refine ⟨p * a, p * b, (a^2 - b^2 + p^2) / 2, mul_pos hp ha, mul_pos hp hb, ?_, ?_⟩
    · linear_combination h / 4
    · linear_combination h / 4
  · rintro ⟨u, v, d, hu, hv, hU, hV⟩
    let a := u / p
    let b := v / p
    have ha : 0 < a := div_pos hu hp
    have hb : 0 < b := div_pos hv hp
    have hpa : p * a = u := by
      dsimp [a]
      field_simp [hp.ne']
    have hpb : p * b = v := by
      dsimp [b]
      field_simp [hp.ne']
    have hA : (p * a)^2 = d^2 + 4 := by rw [hpa, hU]
    have hB : (p * b)^2 = (d - p^2)^2 + 4 := by rw [hpb, hV]
    have hm : p^2 * (a^2 - b^2 + p^2 - 2 * d) = 0 := by
      linear_combination hA - hB
    have hd : a^2 - b^2 + p^2 = 2 * d :=
      sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hp.ne'))
    have h : (a + b + p) * (-a + b + p) * (a - b + p) * (a + b - p) = 16 := by
      rw [heron_identity, hd]
      linear_combination 4 * hA
    obtain ⟨h₁, h₂, h₃⟩ := triangle_inequalities_of_heron p a b hp ha hb h
    exact ⟨a, b, ha, hb, h₁, h₂, h₃, h⟩

lemma quartic_identity (n : ℕ) (x : ℚ) :
    quartic n x =
      (4 * x - (n : ℚ)^2 * (1 - x^2))^2 + 4 * (1 - x^2)^2 := by
  unfold quartic
  ring

lemma scaled_quartic_iff (n : ℕ) :
    (∃ u v d : ℚ, 0 < u ∧ 0 < v ∧
      u^2 = d^2 + 4 ∧ v^2 = (d - (n : ℚ)^2)^2 + 4) ↔
      ∃ x y : ℚ, -1 < x ∧ x < 1 ∧ y^2 = quartic n x := by
  constructor
  · rintro ⟨u, v, d, hu, hv, hU, hV⟩
    have hd₁ : -u < d := by
      by_contra! hle
      have hh := mul_nonneg (show 0 ≤ -d - u by linarith) (show 0 ≤ -d + u by linarith)
      nlinarith only [hh, hU]
    have hd₂ : d < u := by
      by_contra! hle
      have hh := mul_nonneg (show 0 ≤ d - u by linarith) (show 0 ≤ d + u by linarith)
      nlinarith only [hh, hU]
    let x := d / (u + 2)
    have hden : 0 < u + 2 := by positivity
    have hx₁ : -1 < x := by
      dsimp [x]
      apply (lt_div_iff₀ hden).2
      linarith
    have hx₂ : x < 1 := by
      dsimp [x]
      apply (div_lt_iff₀ hden).2
      linarith
    have hparam : d * (1 - x^2) = 4 * x := by
      dsimp [x]
      field_simp [hden.ne']
      linear_combination d * hU
    have he : (d - (n : ℚ)^2) * (1 - x^2) =
        4 * x - (n : ℚ)^2 * (1 - x^2) := by
      linear_combination hparam
    refine ⟨x, v * (1 - x^2), hx₁, hx₂, ?_⟩
    calc
      (v * (1 - x^2))^2 =
          ((d - (n : ℚ)^2) * (1 - x^2))^2 + 4 * (1 - x^2)^2 := by
        linear_combination (1 - x^2)^2 * hV
      _ = quartic n x := by rw [quartic_identity, he]
  · rintro ⟨x, y, hx₁, hx₂, hy⟩
    let t := 1 - x^2
    have ht : 0 < t := by
      calc
        0 < (1 - x) * (1 + x) := mul_pos (sub_pos.mpr hx₂) (by linarith)
        _ = t := by dsimp [t]; ring
    have hy' : y^2 = (4 * x - (n : ℚ)^2 * t)^2 + 4 * t^2 := by
      simpa only [quartic_identity, t] using hy
    have hyp : 0 < y^2 := by rw [hy']; positivity
    have hya : 0 < |y| := by
      apply abs_pos.mpr
      intro hzero
      simp [hzero] at hyp
    refine ⟨2 * (1 + x^2) / t, |y| / t, 4 * x / t, by positivity, div_pos hya ht, ?_, ?_⟩
    · field_simp [ht.ne']
      dsimp [t]
      ring
    · field_simp [ht.ne']
      rw [sq_abs]
      linear_combination hy'

end OMA.S_oeis_a204098

theorem OMA.solution : type_of% @OMA.S_oeis_a204098.main := by
  have h (n : ℕ) (hn : 0 < n) :
      HasTriangle n ↔ ∃ x y : ℚ, -1 < x ∧ x < 1 ∧ y^2 = quartic n x :=
    (scaled_triangle_iff n hn).trans (scaled_quartic_iff n)
  refine ⟨h, (h 5 (by norm_num)).2 ?_⟩
  refine ⟨17 / 61, 81940 / 3721, ?_, ?_, ?_⟩ <;> norm_num [quartic]
