import OMAStatements.S_mo_139913

open Real OMA.S_mo_139913

private theorem incidence_deriv (R a b t x y : ℝ) :
    HasDerivAt (fun z => F a b (R * sin z) (R * cos z) x y)
      (2 * R * ((y - b) * sin t - (x - a) * cos t)) t := by
  have hsin := ((hasDerivAt_sin t).const_mul R).mul_const (x - a)
  have hcos := ((hasDerivAt_cos t).const_mul R).mul_const (y - b)
  have hfun : (fun z => F a b (R * sin z) (R * cos z) x y) =
      (fun z => x ^ 2 + y ^ 2 - a ^ 2 - b ^ 2 -
        2 * (R * sin z * (x - a) + R * cos z * (y - b))) := by
    funext z
    unfold F
    ring
  have hderiv : 2 * R * ((y - b) * sin t - (x - a) * cos t) =
      -(2 * (R * cos t * (x - a) + R * -sin t * (y - b))) := by ring
  rw [hfun, hderiv]
  exact ((hsin.add hcos).const_mul 2).const_sub (x ^ 2 + y ^ 2 - a ^ 2 - b ^ 2)

private theorem envelope_iff (R a b t x y : ℝ) (hR : 0 < R) :
    let s := 2 * (R - a * sin t - b * cos t)
    (F a b (R * sin t) (R * cos t) x y = 0 ∧
      2 * R * ((y - b) * sin t - (x - a) * cos t) = 0) ↔
      (x = a ∧ y = b) ∨ (x = a + s * sin t ∧ y = b + s * cos t) := by
  intro s
  have hunit := sin_sq_add_cos_sq t
  have radial_incidence (d : ℝ) :
      F a b (R * sin t) (R * cos t) (a + d * sin t) (b + d * cos t) =
        d * (d - s) := by
    unfold F
    dsimp [s]
    linear_combination (d ^ 2 - 2 * R * d) * hunit
  constructor
  · rintro ⟨hinc, hderiv⟩
    have htan : (y - b) * sin t - (x - a) * cos t = 0 :=
      (mul_eq_zero.mp hderiv).resolve_left (mul_ne_zero (by norm_num) hR.ne')
    let d := (x - a) * sin t + (y - b) * cos t
    have hx : x = a + d * sin t := by
      dsimp [d]
      linear_combination -(x - a) * hunit - cos t * htan
    have hy : y = b + d * cos t := by
      dsimp [d]
      linear_combination -(y - b) * hunit + sin t * htan
    rw [hx, hy, radial_incidence] at hinc
    rcases mul_eq_zero.mp hinc with hd | hd
    · exact Or.inl ⟨by simpa [hd] using hx, by simpa [hd] using hy⟩
    · have hds := sub_eq_zero.mp hd
      exact Or.inr ⟨by simpa [hds] using hx, by simpa [hds] using hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [F]
    · constructor
      · rw [radial_incidence, sub_self, mul_zero]
      · ring

private theorem contact_iff (h k x y u v r : ℝ)
    (hnorm : (x - h) ^ 2 + (y - k) ^ 2 = r ^ 2) (hr : 0 < r) :
    (x - h) * u + (y - k) * v = 0 ↔
      ∃ i j : ℝ, i ^ 2 + j ^ 2 = 1 ∧ x = h + r * i ∧ y = k + r * j ∧ i * u + j * v = 0 := by
  constructor
  · intro htan
    refine ⟨(x - h) / r, (y - k) / r, ?_, ?_, ?_, ?_⟩
    · field_simp [hr.ne']
      linear_combination hnorm
    · field_simp [hr.ne']
      ring
    · field_simp [hr.ne']
      ring
    · field_simp [hr.ne']
      linear_combination htan
  · rintro ⟨i, j, -, hx, hy, htan⟩
    rw [hx, hy]
    linear_combination r * htan

private theorem center_iff (R a b x y u v : ℝ) :
    let D := (x - a) * v - (y - b) * u
    let A := (x ^ 2 + y ^ 2 - a ^ 2 - b ^ 2) / 2
    let B := x * u + y * v
    D ≠ 0 →
      ((∃ H K : ℝ, H ^ 2 + K ^ 2 = R ^ 2 ∧ F a b H K x y = 0 ∧
        (x - H) * u + (y - K) * v = 0) ↔
      (A * v - (y - b) * B) ^ 2 + ((x - a) * B - A * u) ^ 2 = R ^ 2 * D ^ 2) := by
  intro D A B hD
  have incidence (H K : ℝ) : F a b H K x y = 0 ↔ (x - a) * H + (y - b) * K = A := by
    unfold F
    dsimp [A]
    constructor <;> intro he
    · linear_combination -he / 2
    · linear_combination -2 * he
  have tangency (H K : ℝ) : (x - H) * u + (y - K) * v = 0 ↔ u * H + v * K = B := by
    dsimp [B]
    constructor <;> intro he <;> linear_combination -he
  constructor
  · rintro ⟨H, K, hcircle, hinc, htan⟩
    have h₁ : A * v - (y - b) * B = H * D := by
      dsimp [D]
      linear_combination -v * (incidence H K).mp hinc + (y - b) * (tangency H K).mp htan
    have h₂ : (x - a) * B - A * u = K * D := by
      dsimp [D]
      linear_combination u * (incidence H K).mp hinc - (x - a) * (tangency H K).mp htan
    rw [h₁, h₂]
    linear_combination D ^ 2 * hcircle
  · intro he
    refine ⟨(A * v - (y - b) * B) / D, ((x - a) * B - A * u) / D, ?_, ?_, ?_⟩
    · field_simp [hD]
      linear_combination he
    · apply (incidence _ _).mpr
      field_simp [hD]
      dsimp [D]
      ring
    · apply (tangency _ _).mpr
      field_simp [hD]
      dsimp [D]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_139913.main := by
  intro R a b t x y u v hR h k r s
  have hr : 0 ≤ r := sqrt_nonneg _
  have hsq : (a - h) ^ 2 + (b - k) ^ 2 = r ^ 2 := by
    change (a - h) ^ 2 + (b - k) ^ 2 = (sqrt ((h - a) ^ 2 + (k - b) ^ 2)) ^ 2
    rw [sq_sqrt (by positivity)]
    ring
  refine ⟨⟨rfl, hr, hsq⟩, incidence_deriv R a b t x y, envelope_iff R a b t x y hR,
    ?_, ?_, center_iff R a b x y u v⟩
  · rintro rfl rfl
    dsimp [s]
    ring
  · intro hinc hpos
    have hnorm : (x - h) ^ 2 + (y - k) ^ 2 = r ^ 2 :=
      (sub_eq_zero.mp hinc).trans hsq
    exact contact_iff h k x y u v r hnorm hpos
