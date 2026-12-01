import OMAStatements.S_mo_376033

open Set OMA.S_mo_376033

theorem OMA.solution : type_of% @OMA.S_mo_376033.main := by
  intro f hf h₁
  refine ⟨?_, by simpa [perspectiveDual] using h₁, ?_, ?_⟩
  · refine ⟨hf.1, ?_⟩
    intro x hx y hy a b ha hb hab
    change 0 < x at hx
    change 0 < y at hy
    let z := a * x + b * y
    have hz : 0 < z := hf.1 hx hy ha hb hab
    -- The convex weights for the reciprocal arguments are proportional to a * x and b * y.
    -- adapted from `Hfun_subadd` in proofs/mo-499635.lean
    have hconv := (convexOn_iff_div.mp hf).2
      (show x⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hx)
      (show y⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hy)
      (mul_nonneg ha hx.le) (mul_nonneg hb hy.le) hz
    change f ((a * x / z) * x⁻¹ + (b * y / z) * y⁻¹) ≤
      (a * x / z) * f x⁻¹ + (b * y / z) * f y⁻¹ at hconv
    have harg : (a * x / z) * x⁻¹ + (b * y / z) * y⁻¹ = z⁻¹ := by
      calc
        _ = (a + b) / z := by field_simp [hx.ne', hy.ne', hz.ne']
        _ = z⁻¹ := by rw [hab, one_div]
    rw [harg] at hconv
    change z * f z⁻¹ ≤ a * (x * f x⁻¹) + b * (y * f y⁻¹)
    calc
      _ ≤ z * ((a * x / z) * f x⁻¹ + (b * y / z) * f y⁻¹) :=
        mul_le_mul_of_nonneg_left hconv hz.le
      _ = _ := by field_simp [hz.ne']
  · intro t ht
    change 0 < t at ht
    rw [perspectiveDual, perspectiveDual, inv_inv, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  · intro u v
    -- Reciprocation exchanges the slope and intercept of an affine lower bound.
    have hbound (t : ℝ) (ht : 0 < t) :
        u * t - perspectiveDual f t ≤ v ↔ -v * t⁻¹ - f t⁻¹ ≤ -u := by
      have hmul : (-v * t⁻¹ - f t⁻¹) * t = -v - perspectiveDual f t := by
        rw [sub_mul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one, perspectiveDual, mul_comm (f _) t]
      calc
        _ ↔ -v - perspectiveDual f t ≤ -u * t := by
          constructor <;> intro h <;> linarith only [h]
        _ ↔ _ := by rw [← hmul, mul_le_mul_iff_left₀ ht]
    constructor
    · intro h x hx
      simpa only [inv_inv] using (hbound x⁻¹ (inv_pos.mpr hx)).mp (h x⁻¹ (inv_pos.mpr hx))
    · intro h t ht
      exact (hbound t ht).mpr (h t⁻¹ (inv_pos.mpr ht))
