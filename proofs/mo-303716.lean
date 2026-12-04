import OMAStatements.S_mo_303716
open OMA.S_mo_303716

theorem OMA.solution : type_of% @OMA.S_mo_303716.main := by
  intro H
  let t : RatFunc (ZMod 2) := RatFunc.X
  let dP : Polynomial (ZMod 2) := Polynomial.X ^ 4 + 1 + Polynomial.X ^ 3
  let eP : Polynomial (ZMod 2) := Polynomial.X ^ 4 + 1 + Polynomial.X
  let d : RatFunc (ZMod 2) := algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) dP
  let e : RatFunc (ZMod 2) := algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) eP
  let c : RatFunc (ZMod 2) := t ^ 4 + 1
  have hdform : d = c + t ^ 3 := by
    simp only [d, dP, c, map_add, map_one, map_pow]
    rfl
  have heform : e = c + t := by
    simp only [e, eP, c, map_add, map_one, map_pow]
    rfl
  have hd : d ≠ 0 := by
    intro hz
    have hzP : dP = 0 := RatFunc.algebraMap_injective (ZMod 2) (by simpa only [map_zero] using hz)
    have h := congrArg (Polynomial.evalRingHom (0 : ZMod 2)) hzP
    simp [dP, map_pow, map_add, map_one, map_zero] at h
  have he : e ≠ 0 := by
    intro hz
    have hzP : eP = 0 := RatFunc.algebraMap_injective (ZMod 2) (by simpa only [map_zero] using hz)
    have h := congrArg (Polynomial.evalRingHom (0 : ZMod 2)) hzP
    simp [eP, map_pow, map_add, map_one, map_zero] at h
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have h2 : (2 : RatFunc (ZMod 2)) = 0 := CharP.cast_eq_zero (RatFunc (ZMod 2)) 2
  have h4 : (4 : RatFunc (ZMod 2)) = 0 := by
    linear_combination 2 * h2
  have h6 : (6 : RatFunc (ZMod 2)) = 0 := by
    linear_combination 3 * h2
  have hsq (a b : RatFunc (ZMod 2)) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    linear_combination (a * b) * h2
  have hsqi : Function.Injective (fun a : RatFunc (ZMod 2) => a ^ 2) := by
    intro a b hab
    have h : (a - b) ^ 2 = 0 := by
      linear_combination hab + (b ^ 2 - a * b) * h2
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using h))
  let w : RatFunc (ZMod 2) := c / d
  let s : RatFunc (ZMod 2) := c / e
  let z : RatFunc (ZMod 2) := e / d
  let r : RatFunc (ZMod 2) := w ^ 2 + w + t
  let q : RatFunc (ZMod 2) := s ^ 2 + s + t⁻¹
  have hr : r = t * z ^ 2 := by
    dsimp only [r, w, z]
    field_simp [hd]
    rw [hdform, heform]
    dsimp only [c]
    ring_nf
    simp [h2, h4, h6]
  have hq : q = t⁻¹ * (d / e) ^ 2 := by
    dsimp only [q, s]
    field_simp [he, ht]
    rw [hdform, heform]
    dsimp only [c]
    ring_nf
    simp [h2, h4, h6]
  have hmul : r * q = 1 := by
    rw [hr, hq]
    dsimp only [z]
    field_simp [hd, he, ht]
  have hri : r⁻¹ = q := inv_eq_of_mul_eq_one_right hmul
  let x : RatFunc (ZMod 2) := r ^ 2
  have hxinv : x⁻¹ = q ^ 2 := by
    dsimp only [x]
    rw [← inv_pow, hri]
  have hxset := (H (ZMod 2) x).mpr
    ⟨w ^ 2 + t, s ^ 2 + t⁻¹, w, s, by
      dsimp only [x, r]
      simp only [hsq]
      ring,
      rfl, by
        rw [hxinv]
        dsimp only [q]
        simp only [hsq]
        ring,
      rfl⟩
  obtain ⟨n, hn, hx⟩ := hxset
  have hpow : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpow
  have hxform : x = t ^ 2 * (e ^ 4 / d ^ 4) := by
    dsimp only [x]
    rw [hr]
    dsimp only [z]
    rw [← div_pow]
    ring
  change x = t ^ (2 ^ n) at hx
  rw [hxform, hk, pow_add] at hx
  have heq : e ^ 4 = t ^ k * d ^ 4 :=
    (div_eq_iff (pow_ne_zero _ hd)).mp (mul_left_cancel₀ (pow_ne_zero _ ht) hx)
  have heqP : eP ^ 4 = Polynomial.X ^ k * dP ^ 4 := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    simp only [map_mul, map_pow]
    change e ^ 4 = t ^ k * d ^ 4
    exact heq
  have hk0 : k = 0 := by
    by_contra hk0
    have h := congrArg (Polynomial.evalRingHom (0 : ZMod 2)) heqP
    simp [dP, eP, map_pow, map_add, map_mul, zero_pow hk0] at h
  subst k
  simp only [pow_zero, one_mul] at heq
  have heP : eP = dP := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    change e = d
    apply hsqi
    apply hsqi
    simpa only [← pow_mul] using heq
  have h := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) heP
  simp [dP, eP, Polynomial.coeff_add, Polynomial.coeff_X_pow] at h
