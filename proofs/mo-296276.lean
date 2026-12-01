import OMAStatements.S_mo_296276

open OMA.S_mo_296276

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem norm_two : ‖(2 : ℚ_[3])‖ = 1 :=
  (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide)

private theorem valuation_three : (3 : ℚ_[3]).valuation = 1 :=
  Padic.valuation_p (p := 3)

private theorem valuation_six : (6 : ℚ_[3]).valuation = 1 := by
  have htwo : (2 : ℚ_[3]).valuation = 0 := by
    rw [Padic.valuation_ofNat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
    rfl
  rw [show (6 : ℚ_[3]) = 3 * 2 by norm_num,
    Padic.valuation_mul (by norm_num) (by norm_num), valuation_three, htwo, add_zero]

/-- Nonzero squares have even valuation. -/
private theorem sq_ne_of_valuation_one {d : ℚ_[3]} (hd : d.valuation = 1)
    (x : ℚ_[3]) : x ^ 2 ≠ d := by
  intro hx
  have h := congrArg Padic.valuation hx
  rw [Padic.valuation_pow, hd] at h
  norm_num at h
  omega

/-- A square root of 2 would have norm 1 and reduce to a square root modulo 3. -/
private theorem sq_ne_two (x : ℚ_[3]) : x ^ 2 ≠ 2 := by
  intro hx
  have hnorm : ‖x‖ ^ 2 = 1 := by rw [← norm_pow, hx, norm_two]
  have hxint : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  let y : ℤ_[3] := ⟨x, hxint⟩
  have hy : y ^ 2 = 2 := Subtype.ext hx
  have hred : (PadicInt.toZMod y) ^ 2 = (2 : ZMod 3) := by
    simpa only [map_pow, map_ofNat] using congrArg (PadicInt.toZMod (p := 3)) hy
  exact (by decide : ∀ z : ZMod 3, z ^ 2 ≠ 2) _ hred

private theorem generic_domain (d : ℤ_[3])
    (hd : ∀ x : ℚ_[3], x ^ 2 ≠ (d : ℚ_[3])) : IsDomain (Generic d) := by
  let : Fact (∀ x : ℚ_[3], x ^ 2 ≠ (d : ℚ_[3]) + 0 * x) :=
    ⟨by simpa only [zero_mul, add_zero] using hd⟩
  infer_instance

private theorem generic_nonisomorphic :
    ¬ Nonempty (Generic 3 ≃ₐ[ℚ_[3]] Generic 6) := by
  rintro ⟨e⟩
  let w : Generic 6 := QuadraticAlgebra.omega
  have hw : w * w = algebraMap ℚ_[3] (Generic 6) 6 := by
    change w * w = algebraMap ℚ_[3] (Generic 6) ((6 : ℤ_[3]) : ℚ_[3])
    simpa only [w, map_zero, zero_mul, add_zero] using
      (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := ℚ_[3])
        (a := ((6 : ℤ_[3]) : ℚ_[3])) (b := 0))
  let z : Generic 3 := e.symm w
  have hz : z * z = algebraMap ℚ_[3] (Generic 3) 6 := by
    simpa only [z, map_mul, AlgEquiv.commutes] using congrArg e.symm hw
  have hre : z.re ^ 2 + 3 * z.im ^ 2 = 6 := by
    have hthree : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := rfl
    simpa [QuadraticAlgebra.re_mul, pow_two, mul_assoc, hthree] using
      congrArg QuadraticAlgebra.re hz
  have him : 2 * z.re * z.im = 0 := by
    have h := congrArg QuadraticAlgebra.im hz
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_im,
      zero_mul, add_zero] at h
    linear_combination h
  have him_ne : z.im ≠ 0 := by
    intro hi
    apply sq_ne_of_valuation_one valuation_six z.re
    simpa [hi] using hre
  have hre_zero : z.re = 0 := by
    have h := (mul_eq_zero.mp him).resolve_right him_ne
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  apply sq_ne_two z.im
  rw [hre_zero, zero_pow (by decide), zero_add] at hre
  linear_combination (1 / 3 : ℚ_[3]) * hre

private theorem norm_one_sub_three : ‖1 - (3 : ℚ_[3])‖ = 1 := by
  rw [show 1 - (3 : ℚ_[3]) = -2 by norm_num, norm_neg, norm_two]

private theorem norm_one_sub_six : ‖1 - (6 : ℚ_[3])‖ = 1 := by
  rw [show 1 - (6 : ℚ_[3]) = -5 by norm_num, norm_neg]
  exact (Padic.norm_natCast_eq_one_iff (p := 3) (n := 5)).mpr (by decide)

private theorem model_unit (d : ℤ_[3]) (hd : ‖1 - (d : ℚ_[3])‖ = 1) :
    IsUnit (⟨1, 1⟩ : Model d) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, PadicInt.isUnit_iff]
  simpa [QuadraticAlgebra.norm_def, PadicInt.norm_def] using hd

private theorem special_equiv : Nonempty (Special 3 ≃ₐ[ZMod 3] Special 6) := by
  have h : PadicInt.toZMod (3 : ℤ_[3]) = PadicInt.toZMod (6 : ℤ_[3]) := by
    simpa only [map_ofNat] using (show (3 : ZMod 3) = 6 by decide)
  unfold Special
  rw [h]
  exact ⟨AlgEquiv.refl⟩

private theorem trop_of_unit_constant (d : ℤ_[3]) (hd : ‖1 - (d : ℚ_[3])‖ = 1) :
    weightedTrop d = {(0, 2)} := by
  have hcoeff (i : Fin 3) : ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) i‖ = 1 := by
    fin_cases i <;> simp [hd, norm_two]
  have hsupport (i : Fin 3) (w : ℝ) :
      i ∈ initialSupport d w ↔ ∀ j : Fin 3, (i.val : ℝ) * w ≤ (j.val : ℝ) * w := by
    simp [initialSupport, hcoeff]
  have hall (k : Fin 3) : k ∈ initialSupport d 0 := (hsupport _ _).mpr (by simp)
  ext ⟨w, m⟩
  change (∃ i j : Fin 3, i ∈ initialSupport d w ∧ j ∈ initialSupport d w ∧ i < j ∧
    (∀ k ∈ initialSupport d w, i ≤ k ∧ k ≤ j) ∧ m = j.val - i.val) ↔ (w, m) = (0, 2)
  constructor
  · rintro ⟨i, j, hi, hj, hij, hext, hm⟩
    have heq := le_antisymm ((hsupport i w).mp hi j) ((hsupport j w).mp hj i)
    have hw : w = 0 := by
      by_contra hn
      have he : i = j := Fin.ext (by exact_mod_cast mul_right_cancel₀ hn heq)
      exact (ne_of_lt hij) he
    subst w
    have hi0 : i = 0 := le_antisymm (hext 0 (hall 0)).1 (Fin.zero_le i)
    have hj2 : j = 2 := le_antisymm (Fin.le_last j) (hext 2 (hall 2)).2
    subst i
    subst j
    exact Prod.ext rfl hm
  · intro h
    cases h
    exact ⟨0, 2, hall 0, hall 2, by decide, fun k _ => ⟨Fin.zero_le k, Fin.le_last k⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_296276.main := by
  dsimp only
  exact ⟨generic_domain 3 (sq_ne_of_valuation_one valuation_three),
    generic_domain 6 (sq_ne_of_valuation_one valuation_six),
    model_unit 3 norm_one_sub_three, model_unit 6 norm_one_sub_six, special_equiv,
    trop_of_unit_constant 3 norm_one_sub_three, trop_of_unit_constant 6 norm_one_sub_six,
    generic_nonisomorphic⟩
