import OMAStatements.S_mo_110625

open OMA.S_mo_110625

theorem OMA.solution : type_of% @OMA.S_mo_110625.main := by
  intro R H _ _ _ A e₁ e₂ he₁ he₂ h121 h212
  set a : R := (A : R)
  set ai : R := ((A⁻¹ : Rˣ) : R)
  set A' : H := algebraMap R H a
  set Ai' : H := algebraMap R H ai
  have hmul : a * ai = 1 := A.mul_inv
  have hmul' : ai * a = 1 := A.inv_mul
  have hloop : loopVal A = -(a ^ 2 + ai ^ 2) := rfl
  have hcommA : ∀ x : H, x * A' = A' * x := fun x => (Algebra.commutes a x).symm
  have hcommAi : ∀ x : H, x * Ai' = Ai' * x := fun x => (Algebra.commutes ai x).symm
  have hAAi : A' * Ai' = 1 := by simp only [A', Ai', ← map_mul, hmul, map_one]
  have hAiA : Ai' * A' = 1 := by simp only [A', Ai', ← map_mul, hmul', map_one]
  have hR2_l : braidGen A e₁ * braidInv A e₁ = 1 := by
    change (A' + Ai' * e₁) * (Ai' + A' * e₁) = 1
    simp only [add_mul, mul_add]
    have t1 : A' * Ai' = 1 := hAAi
    have t2 : A' * (A' * e₁) = algebraMap R H (a ^ 2) * e₁ := by
      rw [← mul_assoc]; simp only [A', ← map_mul, pow_two]
    have t3 : Ai' * e₁ * Ai' = algebraMap R H (ai ^ 2) * e₁ := by
      rw [mul_assoc, hcommAi e₁, ← mul_assoc]; simp only [Ai', ← map_mul, pow_two]
    have t4 : Ai' * e₁ * (A' * e₁) = algebraMap R H (loopVal A) * e₁ := by
      calc Ai' * e₁ * (A' * e₁)
          = Ai' * (e₁ * A') * e₁ := by noncomm_ring
        _ = Ai' * (A' * e₁) * e₁ := by rw [hcommA e₁]
        _ = (Ai' * A') * (e₁ * e₁) := by noncomm_ring
        _ = 1 * (algebraMap R H (loopVal A) * e₁) := by rw [hAiA, he₁]
        _ = algebraMap R H (loopVal A) * e₁ := one_mul _
    rw [t1, t2, t3, t4]
    have hzero : ai ^ 2 + a ^ 2 + loopVal A = 0 := by rw [hloop]; ring
    calc 1 + algebraMap R H (ai ^ 2) * e₁ +
          (algebraMap R H (a ^ 2) * e₁ + algebraMap R H (loopVal A) * e₁)
        = 1 + (algebraMap R H (ai ^ 2) * e₁ + algebraMap R H (a ^ 2) * e₁ +
            algebraMap R H (loopVal A) * e₁) := by abel
      _ = 1 + algebraMap R H (ai ^ 2 + a ^ 2 + loopVal A) * e₁ := by
          simp only [map_add, add_mul]
      _ = 1 := by rw [hzero, map_zero, zero_mul, add_zero]
  have hR2_r : braidInv A e₁ * braidGen A e₁ = 1 := by
    change (Ai' + A' * e₁) * (A' + Ai' * e₁) = 1
    simp only [add_mul, mul_add]
    have t1 : Ai' * A' = 1 := hAiA
    have t2 : Ai' * (Ai' * e₁) = algebraMap R H (ai ^ 2) * e₁ := by
      rw [← mul_assoc]; simp only [Ai', ← map_mul, pow_two]
    have t3 : A' * e₁ * A' = algebraMap R H (a ^ 2) * e₁ := by
      rw [mul_assoc, hcommA e₁, ← mul_assoc]; simp only [A', ← map_mul, pow_two]
    have t4 : A' * e₁ * (Ai' * e₁) = algebraMap R H (loopVal A) * e₁ := by
      calc A' * e₁ * (Ai' * e₁)
          = A' * (e₁ * Ai') * e₁ := by noncomm_ring
        _ = A' * (Ai' * e₁) * e₁ := by rw [hcommAi e₁]
        _ = (A' * Ai') * (e₁ * e₁) := by noncomm_ring
        _ = 1 * (algebraMap R H (loopVal A) * e₁) := by rw [hAAi, he₁]
        _ = algebraMap R H (loopVal A) * e₁ := one_mul _
    rw [t1, t2, t3, t4]
    have hzero : a ^ 2 + ai ^ 2 + loopVal A = 0 := by rw [hloop]; ring
    calc 1 + algebraMap R H (a ^ 2) * e₁ +
          (algebraMap R H (ai ^ 2) * e₁ + algebraMap R H (loopVal A) * e₁)
        = 1 + (algebraMap R H (a ^ 2) * e₁ + algebraMap R H (ai ^ 2) * e₁ +
            algebraMap R H (loopVal A) * e₁) := by abel
      _ = 1 + algebraMap R H (a ^ 2 + ai ^ 2 + loopVal A) * e₁ := by
          simp only [map_add, add_mul]
      _ = 1 := by rw [hzero, map_zero, zero_mul, add_zero]
  have expand_braid : ∀ (x y : H),
      x * x = algebraMap R H (loopVal A) * x →
      x * y * x = x →
      (A' + Ai' * x) * (A' + Ai' * y) * (A' + Ai' * x) =
        algebraMap R H (a ^ 3) + A' * (x + y) + Ai' * (x * y + y * x) := by
    intro x y hx hxyx
    have hstep1 : (A' + Ai' * x) * (A' + Ai' * y) =
        algebraMap R H (a ^ 2) + x + y + algebraMap R H (ai ^ 2) * (x * y) := by
      simp only [add_mul, mul_add]
      have s1 : A' * A' = algebraMap R H (a ^ 2) := by simp only [A', ← map_mul, pow_two]
      have s2 : A' * (Ai' * y) = y := by rw [← mul_assoc, hAAi, one_mul]
      have s3 : Ai' * x * A' = x := by rw [mul_assoc, hcommA x, ← mul_assoc, hAiA, one_mul]
      have s4 : Ai' * x * (Ai' * y) = algebraMap R H (ai ^ 2) * (x * y) := by
        calc Ai' * x * (Ai' * y)
            = Ai' * (x * Ai') * y := by noncomm_ring
          _ = Ai' * (Ai' * x) * y := by rw [hcommAi x]
          _ = (Ai' * Ai') * (x * y) := by noncomm_ring
          _ = algebraMap R H (ai ^ 2) * (x * y) := by simp only [Ai', ← map_mul, pow_two]
      rw [s1, s2, s3, s4]; abel
    rw [hstep1]
    simp only [add_mul, mul_add]
    have r1 : algebraMap R H (a ^ 2) * A' = algebraMap R H (a ^ 3) := by
      simp only [A', ← map_mul]; congr 1; ring
    have r2 : algebraMap R H (a ^ 2) * (Ai' * x) = A' * x := by
      rw [← mul_assoc]; simp only [A', Ai', ← map_mul]; congr 2
      calc a ^ 2 * ai = a * (a * ai) := by ring
        _ = a * 1 := by rw [hmul]
        _ = a := mul_one a
    have r3 : x * A' = A' * x := hcommA x
    have r4 : x * (Ai' * x) = algebraMap R H (ai * loopVal A) * x := by
      calc x * (Ai' * x)
          = (x * Ai') * x := by noncomm_ring
        _ = (Ai' * x) * x := by rw [hcommAi x]
        _ = Ai' * (x * x) := by noncomm_ring
        _ = Ai' * (algebraMap R H (loopVal A) * x) := by rw [hx]
        _ = algebraMap R H (ai * loopVal A) * x := by
            rw [← mul_assoc]; simp only [Ai', ← map_mul]
    have r5 : y * A' = A' * y := hcommA y
    have r6 : y * (Ai' * x) = Ai' * (y * x) := by
      rw [← mul_assoc, hcommAi y, mul_assoc]
    have r7 : algebraMap R H (ai ^ 2) * (x * y) * A' = Ai' * (x * y) := by
      rw [mul_assoc, hcommA (x * y), ← mul_assoc]
      have h : algebraMap R H (ai ^ 2) * A' = Ai' := by
        change algebraMap R H (ai ^ 2) * algebraMap R H a = algebraMap R H ai
        rw [← map_mul]; congr 1
        calc ai ^ 2 * a = ai * (ai * a) := by ring
          _ = ai * 1 := by rw [hmul']
          _ = ai := mul_one ai
      rw [h]
    have r8 : algebraMap R H (ai ^ 2) * (x * y) * (Ai' * x) = algebraMap R H (ai ^ 3) * x := by
      calc algebraMap R H (ai ^ 2) * (x * y) * (Ai' * x)
          = algebraMap R H (ai ^ 2) * ((x * y) * Ai') * x := by noncomm_ring
        _ = algebraMap R H (ai ^ 2) * (Ai' * (x * y)) * x := by rw [hcommAi (x * y)]
        _ = (algebraMap R H (ai ^ 2) * Ai') * (x * y * x) := by noncomm_ring
        _ = algebraMap R H (ai ^ 3) * x := by
            rw [hxyx]; simp only [Ai', ← map_mul]
            have h : ai ^ 2 * ai = ai ^ 3 := by ring
            rw [h]
    rw [r1, r2, r3, r4, r5, r6, r7, r8]
    have hcx : a + a + ai * loopVal A + ai ^ 3 = a := by
      rw [hloop]
      calc a + a + ai * -(a ^ 2 + ai ^ 2) + ai ^ 3
          = 2 * a - (ai * a) * a - ai ^ 3 + ai ^ 3 := by ring
        _ = 2 * a - 1 * a - ai ^ 3 + ai ^ 3 := by rw [hmul']
        _ = a := by ring
    have hx_sum : A' * x + A' * x + algebraMap R H (ai * loopVal A) * x +
        algebraMap R H (ai ^ 3) * x = A' * x := by
      calc A' * x + A' * x + algebraMap R H (ai * loopVal A) * x +
            algebraMap R H (ai ^ 3) * x
          = algebraMap R H (a + a + ai * loopVal A + ai ^ 3) * x := by
            simp only [A', map_add, add_mul]
        _ = A' * x := by rw [hcx]
    calc algebraMap R H (a ^ 3) + A' * x + A' * y + Ai' * (x * y) +
          (A' * x + algebraMap R H (ai * loopVal A) * x + Ai' * (y * x) +
            algebraMap R H (ai ^ 3) * x)
        = algebraMap R H (a ^ 3) +
            (A' * x + A' * x + algebraMap R H (ai * loopVal A) * x +
              algebraMap R H (ai ^ 3) * x) +
            A' * y + (Ai' * (x * y) + Ai' * (y * x)) := by abel
      _ = algebraMap R H (a ^ 3) + A' * x + A' * y + (Ai' * (x * y) + Ai' * (y * x)) := by
            rw [hx_sum]
      _ = algebraMap R H (a ^ 3) + (A' * x + A' * y) + (Ai' * (x * y) + Ai' * (y * x)) := by
            abel
  have hR3 : braidGen A e₁ * braidGen A e₂ * braidGen A e₁ =
      braidGen A e₂ * braidGen A e₁ * braidGen A e₂ := by
    change (A' + Ai' * e₁) * (A' + Ai' * e₂) * (A' + Ai' * e₁) =
      (A' + Ai' * e₂) * (A' + Ai' * e₁) * (A' + Ai' * e₂)
    rw [expand_braid e₁ e₂ he₁ h121, expand_braid e₂ e₁ he₂ h212]
    rw [add_comm e₁ e₂, add_comm (e₁ * e₂) (e₂ * e₁)]
  have hskein : A' * braidGen A e₁ - Ai' * braidInv A e₁ =
      algebraMap R H (a ^ 2 - ai ^ 2) := by
    change A' * (A' + Ai' * e₁) - Ai' * (Ai' + A' * e₁) = _
    simp only [mul_add, ← mul_assoc, hAAi, hAiA, one_mul]
    rw [map_sub, pow_two, pow_two, map_mul, map_mul]
    change A' * A' + e₁ - (Ai' * Ai' + e₁) = A' * A' - Ai' * Ai'
    abel
  have hR1a : a * loopVal A + ai = -(a ^ 3) := by
    rw [hloop]
    calc a * -(a ^ 2 + ai ^ 2) + ai
        = -(a ^ 3) - a * ai * ai + ai := by ring
      _ = -(a ^ 3) - 1 * ai + ai := by rw [hmul]
      _ = -(a ^ 3) := by ring
  have hR1b : ai * loopVal A + a = -(ai ^ 3) := by
    rw [hloop]
    calc ai * -(a ^ 2 + ai ^ 2) + a
        = -(ai ^ 3) - ai * a * a + a := by ring
      _ = -(ai ^ 3) - 1 * a + a := by rw [hmul']
      _ = -(ai ^ 3) := by ring
  refine ⟨hR2_l, hR2_r, hR3, hskein, hR1a, hR1b, ?_⟩
  refine ⟨a ^ 3, a - ai ^ 3 + ai ^ 7, ?_, rfl, rfl, ?_, ?_⟩
  · change (A' + Ai' * e₁) * (A' + Ai' * e₁) * (A' + Ai' * e₁) = _
    have hsq : (A' + Ai' * e₁) * (A' + Ai' * e₁) =
        algebraMap R H (a ^ 2) + algebraMap R H (1 - ai ^ 4) * e₁ := by
      simp only [add_mul, mul_add]
      have t1 : A' * A' = algebraMap R H (a ^ 2) := by simp only [A', ← map_mul, pow_two]
      have t2 : A' * (Ai' * e₁) = e₁ := by rw [← mul_assoc, hAAi, one_mul]
      have t3 : Ai' * e₁ * A' = e₁ := by rw [mul_assoc, hcommA e₁, ← mul_assoc, hAiA, one_mul]
      have t4 : Ai' * e₁ * (Ai' * e₁) = algebraMap R H (ai ^ 2 * loopVal A) * e₁ := by
        calc Ai' * e₁ * (Ai' * e₁)
            = Ai' * (e₁ * Ai') * e₁ := by noncomm_ring
          _ = Ai' * (Ai' * e₁) * e₁ := by rw [hcommAi e₁]
          _ = (Ai' * Ai') * (e₁ * e₁) := by noncomm_ring
          _ = (Ai' * Ai') * (algebraMap R H (loopVal A) * e₁) := by rw [he₁]
          _ = algebraMap R H (ai ^ 2 * loopVal A) * e₁ := by
              rw [← mul_assoc]; simp only [Ai', ← map_mul, pow_two]
      rw [t1, t2, t3, t4]
      have hc : 1 + 1 + ai ^ 2 * loopVal A = 1 - ai ^ 4 := by
        rw [hloop]
        calc 1 + 1 + ai ^ 2 * -(a ^ 2 + ai ^ 2)
            = 2 - (a * ai) ^ 2 - ai ^ 4 := by ring
          _ = 2 - 1 ^ 2 - ai ^ 4 := by rw [hmul]
          _ = 1 - ai ^ 4 := by ring
      calc algebraMap R H (a ^ 2) + e₁ + (e₁ + algebraMap R H (ai ^ 2 * loopVal A) * e₁)
          = algebraMap R H (a ^ 2) + (1 * e₁ + 1 * e₁ + algebraMap R H (ai ^ 2 * loopVal A) * e₁) := by
            simp only [one_mul, add_assoc]
        _ = algebraMap R H (a ^ 2) + algebraMap R H (1 + 1 + ai ^ 2 * loopVal A) * e₁ := by
            simp only [map_add, map_one, add_mul]
        _ = algebraMap R H (a ^ 2) + algebraMap R H (1 - ai ^ 4) * e₁ := by rw [hc]
    rw [hsq]
    simp only [add_mul, mul_add]
    have u1 : algebraMap R H (a ^ 2) * A' = algebraMap R H (a ^ 3) := by
      simp only [A', ← map_mul]; congr 1; ring
    have u2 : algebraMap R H (a ^ 2) * (Ai' * e₁) = A' * e₁ := by
      rw [← mul_assoc]; simp only [A', Ai', ← map_mul]
      congr 2
      calc a ^ 2 * ai = a * (a * ai) := by ring
        _ = a * 1 := by rw [hmul]
        _ = a := mul_one a
    have u3 : algebraMap R H (1 - ai ^ 4) * e₁ * A' = algebraMap R H (a - ai ^ 3) * e₁ := by
      rw [mul_assoc, hcommA e₁, ← mul_assoc]; simp only [A', ← map_mul]
      congr 2
      calc (1 - ai ^ 4) * a = a - (ai * a) * ai ^ 3 := by ring
        _ = a - 1 * ai ^ 3 := by rw [hmul']
        _ = a - ai ^ 3 := by ring
    have u4 : algebraMap R H (1 - ai ^ 4) * e₁ * (Ai' * e₁) =
        algebraMap R H ((1 - ai ^ 4) * ai * loopVal A) * e₁ := by
      calc algebraMap R H (1 - ai ^ 4) * e₁ * (Ai' * e₁)
          = algebraMap R H (1 - ai ^ 4) * (e₁ * Ai') * e₁ := by noncomm_ring
        _ = algebraMap R H (1 - ai ^ 4) * (Ai' * e₁) * e₁ := by rw [hcommAi e₁]
        _ = algebraMap R H (1 - ai ^ 4) * Ai' * (e₁ * e₁) := by noncomm_ring
        _ = algebraMap R H (1 - ai ^ 4) * Ai' * (algebraMap R H (loopVal A) * e₁) := by rw [he₁]
        _ = algebraMap R H ((1 - ai ^ 4) * ai * loopVal A) * e₁ := by
            rw [← mul_assoc]; simp only [Ai', ← map_mul]
    rw [u1, u2, u3, u4]
    have hcoeff : a + (a - ai ^ 3) + (1 - ai ^ 4) * ai * loopVal A = a - ai ^ 3 + ai ^ 7 := by
      rw [hloop]
      calc a + (a - ai ^ 3) + (1 - ai ^ 4) * ai * -(a ^ 2 + ai ^ 2)
          = 2 * a - ai ^ 3 - (a * ai) * a - ai ^ 3 + (a * ai) ^ 2 * ai ^ 3 + ai ^ 7 := by ring
        _ = 2 * a - ai ^ 3 - 1 * a - ai ^ 3 + 1 ^ 2 * ai ^ 3 + ai ^ 7 := by rw [hmul]
        _ = a - ai ^ 3 + ai ^ 7 := by ring
    calc algebraMap R H (a ^ 3) + algebraMap R H (a - ai ^ 3) * e₁ +
          (A' * e₁ +
            algebraMap R H ((1 - ai ^ 4) * ai * loopVal A) * e₁)
        = algebraMap R H (a ^ 3) +
            (A' * e₁ + algebraMap R H (a - ai ^ 3) * e₁ +
              algebraMap R H ((1 - ai ^ 4) * ai * loopVal A) * e₁) := by abel
      _ = algebraMap R H (a ^ 3) +
            algebraMap R H (a + (a - ai ^ 3) + (1 - ai ^ 4) * ai * loopVal A) * e₁ := by
          simp only [A', map_add, add_mul]
      _ = algebraMap R H (a ^ 3) + algebraMap R H (a - ai ^ 3 + ai ^ 7) * e₁ := by rw [hcoeff]
  · rw [hloop]
    calc a ^ 3 * -(a ^ 2 + ai ^ 2) + (a - ai ^ 3 + ai ^ 7)
        = -(a ^ 5) - (a * ai) ^ 2 * a + a - ai ^ 3 + ai ^ 7 := by ring
      _ = -(a ^ 5) - 1 ^ 2 * a + a - ai ^ 3 + ai ^ 7 := by rw [hmul]
      _ = -(a ^ 5) - ai ^ 3 + ai ^ 7 := by ring
  · change (-(ai ^ 3)) ^ 3 * (a ^ 3 * loopVal A + (a - ai ^ 3 + ai ^ 7)) =
      ai ^ 4 + ai ^ 12 - ai ^ 16
    rw [hloop]
    have hval : a ^ 3 * -(a ^ 2 + ai ^ 2) + (a - ai ^ 3 + ai ^ 7) =
        -(a ^ 5) - ai ^ 3 + ai ^ 7 := by
      calc a ^ 3 * -(a ^ 2 + ai ^ 2) + (a - ai ^ 3 + ai ^ 7)
          = -(a ^ 5) - (a * ai) ^ 2 * a + a - ai ^ 3 + ai ^ 7 := by ring
        _ = -(a ^ 5) - 1 ^ 2 * a + a - ai ^ 3 + ai ^ 7 := by rw [hmul]
        _ = -(a ^ 5) - ai ^ 3 + ai ^ 7 := by ring
    rw [hval]
    calc (-(ai ^ 3)) ^ 3 * (-(a ^ 5) - ai ^ 3 + ai ^ 7)
        = (a * ai) ^ 5 * ai ^ 4 + ai ^ 12 - ai ^ 16 := by ring
      _ = 1 ^ 5 * ai ^ 4 + ai ^ 12 - ai ^ 16 := by rw [hmul]
      _ = ai ^ 4 + ai ^ 12 - ai ^ 16 := by ring
