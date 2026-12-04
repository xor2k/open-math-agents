import OMAStatements.S_arxiv_2605_07538
open OMA.S_arxiv_2605_07538

namespace OMA.ShearBounds

noncomputable def radius (x y z : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)

lemma radius_nonneg (x y z : ℝ) : 0 ≤ radius x y z :=
  Real.sqrt_nonneg _

lemma radius_sq (x y z : ℝ) :
    radius x y z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma coord_le (x y z : ℝ) :
    |x| ≤ radius x y z ∧ |y| ≤ radius x y z := by
  have hr := radius_nonneg x y z
  have hs := radius_sq x y z
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs, hs]
    nlinarith [sq_nonneg y, sq_nonneg z]
  · apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs, hs]
    nlinarith [sq_nonneg x, sq_nonneg z]

noncomputable def vec (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

lemma vec_norm (x y z : ℝ) : ‖vec x y z‖ = radius x y z := by
  rw [EuclideanSpace.norm_eq]
  simp [vec, radius, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma vec_sub (x y z u v w : ℝ) :
    vec x y z - vec u v w = vec (x - u) (y - v) (z - w) := by
  ext i : 1
  fin_cases i <;> rfl

lemma radius_sub (x y z u v w : ℝ) :
    |radius x y z - radius u v w| ≤ radius (x - u) (y - v) (z - w) := by
  rw [← vec_norm, ← vec_norm, ← vec_norm, ← vec_sub]
  exact abs_norm_sub_norm_le _ _

lemma inverse_sub (a b d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : |a - b| ≤ d) : |a⁻¹ - b⁻¹| ≤ d * a⁻¹ * b⁻¹ := by
  have he : a⁻¹ - b⁻¹ = (b - a) * a⁻¹ * b⁻¹ := by
    field_simp [ha.ne', hb.ne']
  rw [he, abs_mul, abs_mul, abs_sub_comm b a,
    abs_of_nonneg (inv_nonneg.mpr ha.le), abs_of_nonneg (inv_nonneg.mpr hb.le)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr ha.le)) (inv_nonneg.mpr hb.le)

lemma normalized_le (x a : ℝ) (ha : 0 < a) (hx : |x| ≤ a) : |x / a| ≤ 1 := by
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
  exact hx

lemma normalized_sub (x u a b d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : |x / a| ≤ 1) (hd : |x - u| ≤ d) (hab : |a - b| ≤ d) :
    |x / a - u / b| ≤ (d + d) / b := by
  have he : x / a - u / b = ((x - u) + (x / a) * (b - a)) / b := by
    field_simp [ha.ne', hb.ne']
    ring
  rw [he, abs_div, abs_of_pos hb]
  apply (div_le_div_iff_of_pos_right hb).2
  calc
    |x - u + x / a * (b - a)| ≤ |x - u| + |x / a * (b - a)| := abs_add_le _ _
    _ ≤ d + d := by
      rw [abs_mul, abs_sub_comm b a]
      have hp := mul_le_mul hx hab (abs_nonneg (a - b)) (zero_le_one (α := ℝ))
      linarith

lemma product_sub (X Y U V e : ℝ) (hY : |Y| ≤ 1) (hU : |U| ≤ 1)
    (hX : |X - U| ≤ e) (hV : |Y - V| ≤ e) :
    |(-2) * X * Y - (-2) * U * V| ≤ 2 * (e + e) := by
  have he : (-2) * X * Y - (-2) * U * V =
      (-2) * ((X - U) * Y + U * (Y - V)) := by ring
  rw [he, abs_mul]
  rw [show |(-2 : ℝ)| = 2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    |(X - U) * Y + U * (Y - V)| ≤ |(X - U) * Y| + |U * (Y - V)| := abs_add_le _ _
    _ ≤ e + e := by
      rw [abs_mul, abs_mul]
      have he0 : 0 ≤ e := (abs_nonneg _).trans hX
      have h₁ := mul_le_mul hX hY (abs_nonneg Y) he0
      have h₂ := mul_le_mul hU hV (abs_nonneg (Y - V)) (zero_le_one (α := ℝ))
      linarith

lemma rate_eq (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    rate t k η l =
      (-2) * ((k : ℝ) / radius (k : ℝ) (η - (k : ℝ) * t) (l : ℝ)) *
        ((η - (k : ℝ) * t) / radius (k : ℝ) (η - (k : ℝ) * t) (l : ℝ)) := by
  have hlin : HasDerivAt (fun u : ℝ => η - (k : ℝ) * u) (-(k : ℝ)) t := by
    have h := (hasDerivAt_const t η).sub ((hasDerivAt_id t).const_mul (k : ℝ))
    change HasDerivAt (fun u : ℝ => η - (k : ℝ) * u) _ t at h
    simpa using h
  have hs : HasDerivAt (fun u => symbol u k η l)
      ((-2) * (k : ℝ) * (η - (k : ℝ) * t)) t := by
    have h := ((hasDerivAt_const t ((k : ℝ) ^ 2)).add (hlin.pow 2)).add
      (hasDerivAt_const t ((l : ℝ) ^ 2))
    change HasDerivAt (fun u => symbol u k η l) _ t at h
    convert h using 1
    norm_num
    ring
  rw [rate, hs.deriv]
  rw [show symbol t k η l = radius (k : ℝ) (η - (k : ℝ) * t) (l : ℝ) ^ 2 from
    (radius_sq _ _ _).symm]
  ring

end OMA.ShearBounds

open OMA.ShearBounds

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_07538.main := by
  intro t k k' η η' l l' hpos hk
  let x : ℝ := k
  let y := η - (k : ℝ) * t
  let z : ℝ := l
  let u : ℝ := k'
  let v := η' - (k' : ℝ) * t
  let w : ℝ := l'
  let a := radius x y z
  let b := radius u v w
  let d := radius (x - u) (y - v) (z - w)
  have he : Real.sqrt (symbol t (k - k') (η - η') (l - l')) = d := by
    simp only [symbol, d, radius, x, y, z, u, v, w, Int.cast_sub]
    congr 1
    ring
  change |a⁻¹ - b⁻¹| ≤ Real.sqrt (symbol t (k - k') (η - η') (l - l')) * a⁻¹ * b⁻¹ ∧
    |a - b| ≤ Real.sqrt (symbol t (k - k') (η - η') (l - l')) ∧
    |rate t k η l - rate t k' η' l'| ≤
      8 * Real.sqrt (symbol t (k - k') (η - η') (l - l')) * |u|⁻¹
  rw [he]
  have ha : 0 < a := Real.sqrt_pos.2 hpos
  have hu : 0 < |u| := by
    apply abs_pos.mpr
    change (k' : ℝ) ≠ 0
    exact_mod_cast hk
  have hcoordA : |x| ≤ a ∧ |y| ≤ a := coord_le _ _ _
  have hcoordB : |u| ≤ b ∧ |v| ≤ b := coord_le _ _ _
  have hb : 0 < b := hu.trans_le hcoordB.1
  have hd : 0 ≤ d := radius_nonneg _ _ _
  have hab : |a - b| ≤ d := radius_sub _ _ _ _ _ _
  have hc : |x - u| ≤ d ∧ |y - v| ≤ d := coord_le _ _ _
  refine ⟨inverse_sub _ _ _ ha hb hab, hab, ?_⟩
  have hX := normalized_sub x u a b d ha hb (normalized_le _ _ ha hcoordA.1) hc.1 hab
  have hY := normalized_sub y v a b d ha hb (normalized_le _ _ ha hcoordA.2) hc.2 hab
  rw [rate_eq t k η l, rate_eq t k' η' l']
  change |(-2) * (x / a) * (y / a) - (-2) * (u / b) * (v / b)| ≤ 8 * d * |u|⁻¹
  calc
    _ ≤ 2 * ((d + d) / b + (d + d) / b) :=
      product_sub _ _ _ _ _ (normalized_le _ _ ha hcoordA.2)
        (normalized_le _ _ hb hcoordB.1) hX hY
    _ = 8 * d * b⁻¹ := by ring
    _ ≤ 8 * d * |u|⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact inv_anti₀ hu hcoordB.1
