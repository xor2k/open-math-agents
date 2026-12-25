import OMAStatements.S_mo_110625

open OMA.S_mo_110625

theorem OMA.solution : type_of% @OMA.S_mo_110625.main := by
  intro R H _ _ _ A e₁ e₂ he₁ he₂ h121 h212
  set a : R := (A : R)
  set b : R := ((A⁻¹ : Rˣ) : R)
  set f : R →+* H := algebraMap R H
  have hab : a * b = 1 := A.mul_inv
  have hba : b * a = 1 := A.inv_mul
  have hd : loopVal A = -(a ^ 2 + b ^ 2) := rfl
  have hcomm : ∀ (r : R) (x : H), x * f r = f r * x :=
    fun r x => (Algebra.commutes r x).symm
  have hlin : ∀ (r s : R) (x : H), f r * x + f s * x = f (r + s) * x := by
    intro r s x
    rw [map_add, add_mul]
  have h_mul : ∀ (p q r s : R),
      (f p + f q * e₁) * (f r + f s * e₁) =
        f (p * r) + f (p * s + q * r + q * s * loopVal A) * e₁ := by
    intro p q r s
    calc
      (f p + f q * e₁) * (f r + f s * e₁)
        = f p * f r + f p * (f s * e₁) + (f q * e₁) * f r + (f q * e₁) * (f s * e₁) := by
          noncomm_ring
      _ = f (p * r) + f (p * s) * e₁ + f (q * r) * e₁ + f (q * s) * (e₁ * e₁) := by
          rw [← map_mul, ← mul_assoc, ← map_mul, mul_assoc (f q) e₁, hcomm r e₁,
            ← mul_assoc (f q), ← map_mul, mul_assoc (f q) e₁, ← mul_assoc e₁,
            hcomm s e₁, mul_assoc (f s) e₁, ← mul_assoc (f q), ← map_mul]
      _ = f (p * r) + (f (p * s) * e₁ + f (q * r) * e₁ + f (q * s * loopVal A) * e₁) := by
          rw [he₁, ← mul_assoc (f (q * s)), ← map_mul]
          abel
      _ = f (p * r) + f (p * s + q * r + q * s * loopVal A) * e₁ := by
          rw [hlin, hlin]
  have h_inv_r : braidGen A e₁ * braidInv A e₁ = 1 := by
    change (f a + f b * e₁) * (f b + f a * e₁) = 1
    rw [h_mul, hab, map_one, show a * a + b * b + b * a * loopVal A = 0 by
      rw [hba, one_mul, hd]; ring, map_zero, zero_mul, add_zero]
  have h_inv_l : braidInv A e₁ * braidGen A e₁ = 1 := by
    change (f b + f a * e₁) * (f a + f b * e₁) = 1
    rw [h_mul, hba, map_one, show b * b + a * a + a * b * loopVal A = 0 by
      rw [hab, one_mul, hd]; ring, map_zero, zero_mul, add_zero]
  have htriple : ∀ x y : H,
      x * x = f (loopVal A) * x →
      x * y * x = x →
      braidGen A x * braidGen A y * braidGen A x =
        f (a ^ 3) + f a * x + f a * y + f b * (x * y) + f b * (y * x) := by
    intro x y hx hxyx
    have hcoeff : a * a * b + b * a * a + b * a * b * loopVal A + b * b * b = a := by
      rw [hd]
      have h1 : b * a * b = b := by rw [hba, one_mul]
      rw [h1]
      linear_combination a * hab
    calc
      braidGen A x * braidGen A y * braidGen A x
        = f a * f a * f a +
          f a * f a * (f b * x) +
          f a * (f b * y) * f a +
          f a * (f b * y) * (f b * x) +
          f b * x * f a * f a +
          f b * x * f a * (f b * x) +
          f b * x * (f b * y) * f a +
          f b * x * (f b * y) * (f b * x) := by
          change (f a + f b * x) * (f a + f b * y) * (f a + f b * x) = _
          simp only [mul_add, add_mul]
          abel
      _ = f (a ^ 3) +
          f (a * a * b) * x +
          f (a * b * a) * y +
          f (a * b * b) * (y * x) +
          f (b * a * a) * x +
          f (b * a * b) * (x * x) +
          f (b * b * a) * (x * y) +
          f (b * b * b) * (x * y * x) := by
          have t1 : f a * f a * f a = f (a ^ 3) := by rw [← map_mul, ← map_mul]; congr 1; ring
          have t2 : f a * f a * (f b * x) = f (a * a * b) * x := by
            rw [← mul_assoc, ← map_mul, ← map_mul]
          have t3 : f a * (f b * y) * f a = f (a * b * a) * y := by
            rw [← mul_assoc (f a) (f b) y, mul_assoc (f a * f b) y (f a), hcomm a y,
              ← mul_assoc (f a * f b), ← map_mul, ← map_mul]
          have t4 : f a * (f b * y) * (f b * x) = f (a * b * b) * (y * x) := by
            rw [← mul_assoc (f a) (f b) y, mul_assoc (f a * f b) y,
              ← mul_assoc y (f b) x, hcomm b y, mul_assoc (f b) y x,
              ← mul_assoc (f a * f b) (f b) (y * x), ← map_mul, ← map_mul]
          have t5 : f b * x * f a * f a = f (b * a * a) * x := by
            rw [mul_assoc (f b) x (f a), hcomm a x, ← mul_assoc (f b),
              mul_assoc (f b * f a) x (f a), hcomm a x, ← mul_assoc (f b * f a),
              ← map_mul, ← map_mul]
          have t6 : f b * x * f a * (f b * x) = f (b * a * b) * (x * x) := by
            rw [mul_assoc (f b) x (f a), hcomm a x, ← mul_assoc (f b),
              mul_assoc (f b * f a) x, ← mul_assoc x (f b) x, hcomm b x,
              mul_assoc (f b) x x, ← mul_assoc (f b * f a) (f b), ← map_mul, ← map_mul]
          have t7 : f b * x * (f b * y) * f a = f (b * b * a) * (x * y) := by
            rw [mul_assoc (f b) x, ← mul_assoc x (f b) y, hcomm b x,
              mul_assoc (f b) x y, ← mul_assoc (f b) (f b) (x * y),
              mul_assoc (f b * f b) (x * y) (f a), hcomm a (x * y),
              ← mul_assoc (f b * f b), ← map_mul, ← map_mul]
          have t8 : f b * x * (f b * y) * (f b * x) = f (b * b * b) * (x * y * x) := by
            rw [mul_assoc (f b) x, ← mul_assoc x (f b) y, hcomm b x,
              mul_assoc (f b) x y, ← mul_assoc (f b) (f b) (x * y),
              mul_assoc (f b * f b) (x * y), ← mul_assoc (x * y) (f b) x,
              hcomm b (x * y), mul_assoc (f b) (x * y) x,
              ← mul_assoc (f b * f b) (f b), ← map_mul, ← map_mul]
          rw [t1, t2, t3, t4, t5, t6, t7, t8]
      _ = f (a ^ 3) +
          f (a * a * b + b * a * a + b * a * b * loopVal A + b * b * b) * x +
          f (a * b * a) * y +
          f (a * b * b) * (y * x) +
          f (b * b * a) * (x * y) := by
          rw [hx, hxyx, ← mul_assoc (f (b * a * b)) (f (loopVal A)) x, ← map_mul]
          rw [show f (a ^ 3) + f (a * a * b) * x + f (a * b * a) * y + f (a * b * b) * (y * x) +
              f (b * a * a) * x + f (b * a * b * loopVal A) * x + f (b * b * a) * (x * y) +
              f (b * b * b) * x =
            f (a ^ 3) + (f (a * a * b) * x + f (b * a * a) * x +
              f (b * a * b * loopVal A) * x + f (b * b * b) * x) +
              f (a * b * a) * y + f (a * b * b) * (y * x) + f (b * b * a) * (x * y) by abel]
          rw [hlin, hlin, hlin]
      _ = f (a ^ 3) + f a * x + f a * y + f b * (x * y) + f b * (y * x) := by
          rw [hcoeff, show a * b * a = a by rw [hab, one_mul],
            show a * b * b = b by rw [hab, one_mul],
            show b * b * a = b by rw [mul_assoc, hba, mul_one]]
          abel
  have hbraid : braidGen A e₁ * braidGen A e₂ * braidGen A e₁ =
      braidGen A e₂ * braidGen A e₁ * braidGen A e₂ := by
    rw [htriple e₁ e₂ he₁ h121, htriple e₂ e₁ he₂ h212]
    abel
  have hskein : f a * braidGen A e₁ - f b * braidInv A e₁ = f (a ^ 2 - b ^ 2) := by
    change f a * (f a + f b * e₁) - f b * (f b + f a * e₁) = f (a ^ 2 - b ^ 2)
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      hab, hba, map_sub, pow_two, pow_two]
    abel
  have hR1a : a * loopVal A + b = -(a ^ 3) := by
    rw [hd]; linear_combination -b * hab
  have hR1b : b * loopVal A + a = -(b ^ 3) := by
    rw [hd]; linear_combination -a * hab
  have hbracket : a ^ 3 * loopVal A + (a - b ^ 3 + b ^ 7) = -(a ^ 5) - b ^ 3 + b ^ 7 := by
    rw [hd]; linear_combination -a * (a * b + 1) * hab
  refine ⟨h_inv_r, h_inv_l, hbraid, hskein, hR1a, hR1b,
    a ^ 3, a - b ^ 3 + b ^ 7, ?_, rfl, rfl, hbracket, ?_⟩
  · change (f a + f b * e₁) * (f a + f b * e₁) * (f a + f b * e₁) = _
    rw [h_mul, h_mul]
    have hp₁ : a * b + b * a + b * b * loopVal A = 1 - b ^ 4 := by
      rw [hd]; linear_combination (1 - a * b) * hab
    rw [hp₁, show a * a * a = a ^ 3 by ring,
      show a * a * b + (1 - b ^ 4) * a + (1 - b ^ 4) * b * loopVal A = a - b ^ 3 + b ^ 7 by
        rw [hd]; linear_combination a * b ^ 4 * hab]
  · rw [hbracket]
    have h5 : a ^ 5 * b ^ 9 = b ^ 4 := by
      calc
        a ^ 5 * b ^ 9 = (a * b) ^ 5 * b ^ 4 := by ring
        _ = 1 ^ 5 * b ^ 4 := by rw [hab]
        _ = b ^ 4 := by ring
    linear_combination h5
