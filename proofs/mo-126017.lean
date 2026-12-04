import OMAStatements.S_mo_126017

open OMA.S_mo_126017
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_126017.main := by
  intro X _ μ α t c q v acc p dp R hα hq hp hiq hiv hn ha hc
  dsimp only
  intro hR hd
  let b : ℝ := (1 + α) / 2
  let w : X → ℝ := fun x => p x ^ (-b) * dp x
  change R t = (-4 / (1 + α)) * ∫ x, w x * q x ^ b ∂μ at hR
  change deriv (deriv R) t = -2 * ∫ x, w x *
    (q x ^ (b - 1) * acc x + (b - 1) * q x ^ (b - 2) * v x ^ 2) ∂μ at hd
  have heq : acc = fun x => c * q x - ((α - 1) / 2) * (v x ^ 2 / q x) := by
    funext x
    exact eq_sub_of_add_eq (hc x)
  have hscalar : c = ((α - 1) / 2) * (∫ x, v x ^ 2 / q x ∂μ) := by
    rw [heq, integral_sub (hiq.const_mul c) (hiv.const_mul ((α - 1) / 2)),
      integral_const_mul, integral_const_mul, hn, mul_one] at ha
    exact sub_eq_zero.mp ha
  have hk : b - 1 = (α - 1) / 2 := by
    dsimp [b]
    ring
  have hfactor :
      (fun x => w x * (q x ^ (b - 1) * acc x +
        (b - 1) * q x ^ (b - 2) * v x ^ 2)) =
      (fun x => c * (w x * q x ^ b)) := by
    funext x
    have hpowdiv : q x ^ (b - 2) = q x ^ (b - 1) / q x := by
      rw [show b - 2 = (b - 1) - 1 by ring, Real.rpow_sub (hq x), Real.rpow_one]
    have hpowmul : q x ^ (b - 1) * q x = q x ^ b := by
      calc
        q x ^ (b - 1) * q x = q x ^ (b - 1) * q x ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = q x ^ b := by rw [← Real.rpow_add (hq x), sub_add_cancel]
    calc
      w x * (q x ^ (b - 1) * acc x + (b - 1) * q x ^ (b - 2) * v x ^ 2) =
          w x * (q x ^ (b - 1) *
            (acc x + ((α - 1) / 2) * (v x ^ 2 / q x))) := by
        rw [hpowdiv, hk]
        simp only [div_eq_mul_inv]
        ring
      _ = c * (w x * q x ^ b) := by
        rw [hc x, ← hpowmul]
        ring
  have hden : 1 + α ≠ 0 := by
    intro h
    apply hα
    rw [show α = -1 by linarith]
    norm_num
  rw [hd]
  rw [show (∫ x, w x * (q x ^ (b - 1) * acc x +
      (b - 1) * q x ^ (b - 2) * v x ^ 2) ∂μ) =
      (∫ x, c * (w x * q x ^ b) ∂μ) by rw [hfactor]]
  rw [integral_const_mul, hscalar, hR]
  field_simp [hden] <;> ring
