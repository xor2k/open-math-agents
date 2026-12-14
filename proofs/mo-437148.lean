import OMAStatements.S_mo_437148

open UpperHalfPlane ModularForm MatrixGroups EisensteinSeries
open OMA.S_mo_437148

namespace Leech

noncomputable abbrev D : ModularForm 𝒮ℒ 12 :=
  CuspForm.toModularFormₗ CuspForm.discriminant

noncomputable def A : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E4.pow 3)

noncomputable def B : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E6.pow 2)

lemma qA : qExpansion 1 A = qExpansion 1 E4 ^ 3 := by
  simp only [A, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

lemma qB : qExpansion 1 B = qExpansion 1 E6 ^ 2 := by
  simp only [B, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

lemma d0 : (qExpansion 1 D).coeff 0 = 0 := by
  exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

lemma d1 : (qExpansion 1 D).coeff 1 = 1 :=
  discriminant_qExpansion_coeff_one

lemma e0 : (qExpansion 1 E12).coeff 0 = 1 :=
  E_qExpansion_coeff_zero _ ⟨6, rfl⟩

lemma epos (m : ℕ) (hm : m ≠ 0) : (qExpansion 1 E12).coeff m =
    (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 m : ℂ) := by
  unfold E12
  norm_num [E_qExpansion_coeff _ ⟨6, rfl⟩, hm,
    show bernoulli 12 = -691 / 2730 by decide +kernel]

lemma e1 : (qExpansion 1 E12).coeff 1 = 65520 / 691 := by
  rw [epos 1 one_ne_zero, show ArithmeticFunction.sigma 11 1 = 1 by decide]
  norm_num

lemma qsub (f g : ModularForm 𝒮ℒ 12) (c : ℂ) :
    qExpansion 1 (f - c • g : ModularForm 𝒮ℒ 12) = qExpansion 1 f - c • qExpansion 1 g := by
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]

lemma decomp (f g : ModularForm 𝒮ℒ 12) (hg : (qExpansion 1 g).coeff 0 = 1) :
    f - (qExpansion 1 f).coeff 0 • g =
      ((qExpansion 1 f).coeff 1 - (qExpansion 1 f).coeff 0 * (qExpansion 1 g).coeff 1) • D := by
  obtain ⟨u, hu⟩ := sub_smul_isCuspForm f g hg
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve u
  have he : f - (qExpansion 1 f).coeff 0 • g = c • D := by
    rw [← hu, ← hc]
    rfl
  have h := congrArg (fun v : ModularForm 𝒮ℒ 12 => (qExpansion 1 v).coeff 1) he
  rw [qsub, map_sub, PowerSeries.coeff_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, d1, smul_eq_mul, smul_eq_mul, mul_one] at h
  rw [h, he]

lemma a0 : (qExpansion 1 A).coeff 0 = 1 := by
  rw [qA]
  norm_num [pow_succ, PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff,
    E4, E_qExpansion_coeff_zero _ ⟨2, rfl⟩]

lemma a1 : (qExpansion 1 A).coeff 1 = 720 := by
  rw [qA]
  change ((qExpansion 1 E₄) ^ 3).coeff 1 = 720
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E₄_qExpansion_coeff_one, E_qExpansion_coeff_zero _ ⟨2, rfl⟩]

lemma delta_eq (z : ℍ) :
    D z = (E4 z ^ 3 - E6 z ^ 2) / 1728 :=
  discriminant_eq_E₄_cube_sub_E₆_sq z

lemma qdiff :
    qExpansion 1 E4 ^ 3 - qExpansion 1 E6 ^ 2 = (1728 : ℂ) • qExpansion 1 D := by
  have he : A - B = (1728 : ℂ) • D := by
    ext z
    change E4 z ^ 3 - E6 z ^ 2 = 1728 * D z
    rw [delta_eq]
    ring
  rw [← qA, ← qB, ← ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ← FunLike.coe_sub, he, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]

lemma norm_form (f g : ModularForm 𝒮ℒ 12) (h0 : (qExpansion 1 f).coeff 0 = 1)
    (h1 : (qExpansion 1 f).coeff 1 = 0) (hg : (qExpansion 1 g).coeff 0 = 1) :
    f = g - (qExpansion 1 g).coeff 1 • D := by
  have h := decomp f g hg
  rw [h0, h1, one_smul, one_mul, zero_sub, _root_.neg_smul] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (by abel)

noncomputable def S (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma k n : ℤ)

noncomputable def liftSeries := PowerSeries.map (Int.castRingHom ℂ)

lemma lift_coeff (p : PowerSeries ℤ) (m : ℕ) :
    (liftSeries p).coeff m = (p.coeff m : ℂ) := by
  rw [liftSeries, PowerSeries.coeff_map]
  rfl

lemma s_coeff (k m : ℕ) : (liftSeries (S k)).coeff m =
    (ArithmeticFunction.sigma k m : ℂ) := by
  rw [lift_coeff, S, PowerSeries.coeff_mk, Int.cast_natCast]

lemma four : qExpansion 1 E4 = 1 + 240 * liftSeries (S 3) := by
  ext n
  rw [show (240 : PowerSeries ℂ) = PowerSeries.C (240 : ℂ) by rw [map_ofNat],
    map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, s_coeff]
  unfold E4
  by_cases hn : n = 0
  · subst n
    norm_num [E_qExpansion_coeff_zero _ ⟨2, rfl⟩]
  · norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, hn,
      show bernoulli 4 = -1 / 30 by decide +kernel]

lemma six : qExpansion 1 E6 = 1 - 504 * liftSeries (S 5) := by
  ext n
  rw [show (504 : PowerSeries ℂ) = PowerSeries.C (504 : ℂ) by rw [map_ofNat],
    map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, s_coeff]
  unfold E6
  by_cases hn : n = 0
  · subst n
    norm_num [E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  · norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, hn,
      show bernoulli 6 = 1 / 42 by decide +kernel]

lemma mod12 (m : ℕ) : (12 : ℤ) ∣
    (ArithmeticFunction.sigma 5 m : ℤ) - ArithmeticFunction.sigma 3 m := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  have hp : ∀ i : ZMod 12, i ^ 5 = i ^ 3 := by decide
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, hp]

noncomputable def R : PowerSeries ℤ :=
  100 * S 3 ^ 2 + 8000 * S 3 ^ 3 - 147 * S 5 ^ 2

lemma dcoeff (m : ℕ) :
    1728 * (qExpansion 1 D).coeff m =
      720 * (ArithmeticFunction.sigma 3 m : ℂ) +
      1008 * (ArithmeticFunction.sigma 5 m : ℂ) + 1728 * (R.coeff m : ℂ) := by
  have he : (1728 : ℂ) • qExpansion 1 D =
      PowerSeries.C (720 : ℂ) * liftSeries (S 3) +
      PowerSeries.C (1008 : ℂ) * liftSeries (S 5) +
      PowerSeries.C (1728 : ℂ) * liftSeries R := by
    rw [← qdiff, four, six, R, map_sub, map_add, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow]
    simp only [map_ofNat]
    ring
  have h := congrArg (PowerSeries.coeff m) he
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_add, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    s_coeff, s_coeff, lift_coeff] at h
  exact h

lemma integral (m : ℕ) : ∃ t : ℤ, (qExpansion 1 D).coeff m = t := by
  obtain ⟨k, hk⟩ := mod12 m
  have hk' : (ArithmeticFunction.sigma 5 m : ℂ) - ArithmeticFunction.sigma 3 m =
      12 * (k : ℂ) := by exact_mod_cast hk
  refine ⟨(ArithmeticFunction.sigma 3 m : ℤ) + 7 * k + R.coeff m, ?_⟩
  push_cast
  apply mul_left_cancel₀ (show (1728 : ℂ) ≠ 0 by norm_num)
  rw [dcoeff, sub_eq_iff_eq_add.mp hk']
  ring

lemma integral_cube (m : ℕ) : ∃ t : ℤ, (qExpansion 1 A).coeff m = t := by
  refine ⟨((1 + 240 * S 3) ^ 3).coeff m, ?_⟩
  rw [qA, four, ← lift_coeff]
  congr 1
  rw [map_pow, map_add, map_one, map_mul, map_ofNat]

lemma d2 : (qExpansion 1 D).coeff 2 = -24 := by
  apply mul_left_cancel₀ (show (1728 : ℂ) ≠ 0 by norm_num)
  rw [dcoeff]
  norm_num [R, S, pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    PowerSeries.coeff_mk, map_ofNat,
    show ArithmeticFunction.sigma 3 1 = 1 by decide,
    show ArithmeticFunction.sigma 3 2 = 9 by decide,
    show ArithmeticFunction.sigma 5 1 = 1 by decide,
    show ArithmeticFunction.sigma 5 2 = 33 by decide]

lemma coeff_const (k : ℕ) : (PowerSeries.coeff 1 (k : PowerSeries ℤ)) = 0 := by
  rw [← map_natCast (PowerSeries.C : ℤ →+* PowerSeries ℤ), PowerSeries.coeff_C]
  rfl

lemma d3 : (qExpansion 1 D).coeff 3 = 252 := by
  apply mul_left_cancel₀ (show (1728 : ℂ) ≠ 0 by norm_num)
  rw [dcoeff]
  norm_num [R, S, pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    PowerSeries.coeff_mk, map_ofNat,
    show ArithmeticFunction.sigma 3 1 = 1 by decide,
    show ArithmeticFunction.sigma 3 2 = 9 by decide,
    show ArithmeticFunction.sigma 5 1 = 1 by decide,
    show ArithmeticFunction.sigma 3 3 = 28 by decide,
    show ArithmeticFunction.sigma 5 3 = 244 by decide,
    show ArithmeticFunction.sigma 5 2 = 33 by decide]
  rw [show PowerSeries.coeff 1 (100 : PowerSeries ℤ) = 0 from coeff_const 100,
    show PowerSeries.coeff 1 (147 : PowerSeries ℤ) = 0 from coeff_const 147]
  norm_num

variable {f : ModularForm 𝒮ℒ 12}

lemma shell (h0 : (qExpansion 1 f).coeff 0 = 1) (h1 : (qExpansion 1 f).coeff 1 = 0)
    (m : ℕ) (hm : m ≠ 0) :
    (qExpansion 1 f).coeff m = 65520 / 691 *
      ((ArithmeticFunction.sigma 11 m : ℂ) - (qExpansion 1 D).coeff m) := by
  rw [norm_form f E12 h0 h1 e0, e1, qsub, map_sub, PowerSeries.coeff_smul,
    smul_eq_mul, epos m hm, mul_sub]

lemma shell_int (h0 : (qExpansion 1 f).coeff 0 = 1) (h1 : (qExpansion 1 f).coeff 1 = 0)
    (m : ℕ) : ∃ r : ℤ, (qExpansion 1 f).coeff m = r := by
  obtain ⟨a, ha⟩ := integral_cube m
  obtain ⟨t, ht⟩ := integral m
  refine ⟨a - 720 * t, ?_⟩
  rw [norm_form f A h0 h1 a0, a1, qsub, map_sub, PowerSeries.coeff_smul,
    smul_eq_mul, ha, ht]
  push_cast
  rfl

lemma congr691 (r t : ℤ) (n : ℕ)
    (h : (r : ℂ) = 65520 / 691 * ((n : ℂ) - t)) : (691 : ℤ) ∣ ((n : ℤ) - t) := by
  have hc : 691 * (r : ℂ) = 65520 * ((n : ℂ) - t) := by rw [h]; ring
  have hz : 691 * r = 65520 * ((n : ℤ) - t) := by exact_mod_cast hc
  refine ⟨199 * r - 18869 * ((n : ℤ) - t), ?_⟩
  linear_combination -199 * hz

end Leech

open Leech

theorem OMA.solution : type_of% @OMA.S_mo_437148.main := by
  refine ⟨⟨e0, epos⟩, ?_, ⟨?_, ?_⟩, ⟨integral, ?_⟩, ⟨d1, d2, d3⟩, ?_⟩
  · intro f z
    have h := decomp f E12 e0
    rw [e1, mul_comm ((qExpansion 1 f).coeff 0) (65520 / 691)] at h
    have he := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    exact DFunLike.congr_fun he z
  · refine ⟨E12 - (65520 / 691 : ℂ) • D, ⟨?_, ?_⟩, ?_⟩
    · rw [qsub, map_sub, PowerSeries.coeff_smul, e0, d0, smul_zero, sub_zero]
    · rw [qsub, map_sub, PowerSeries.coeff_smul, e1, d1, smul_eq_mul, mul_one, sub_self]
    · intro f hf
      rw [norm_form f E12 hf.1 hf.2 e0, e1]
  · intro f h0 h1 z
    have he : f z = E12 z - 65520 / 691 * D z := by
      rw [norm_form f E12 h0 h1 e0, e1]
      rfl
    have ha : f z = E4 z ^ 3 - 720 * D z := by
      rw [norm_form f A h0 h1 a0, a1]
      rfl
    have hd : E12 z - f z = 65520 / 691 * D z := by rw [he]; ring
    refine ⟨he, ha, ?_, hd, ?_, rfl, ?_, ?_⟩
    · rw [ha, delta_eq]
      ring
    · rw [hd]
      exact congrArg (fun x : ℂ => 65520 / 691 * x) (discriminant_eq_q_prod z)
    · have hp : (2 * Real.pi : ℂ) ^ 12 ≠ 0 := by
        exact pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      unfold deltaTao
      rw [← mul_assoc, div_mul_cancel₀ _ hp]
      exact he.symm
    · intro h
      have hn : D z ≠ 0 := discriminant_ne_zero z
      rw [h, sub_self] at hd
      exact mul_ne_zero (by norm_num) hn hd.symm
  · intro f h0 h1 m hm
    have h := shell h0 h1 m hm
    obtain ⟨r, hr⟩ := shell_int h0 h1 m
    obtain ⟨t, ht⟩ := integral m
    refine ⟨h, r, t, hr, ht, congr691 r t _ ?_⟩
    rwa [hr, ht] at h
  · intro f h0 h1
    rw [shell h0 h1 2 (by decide), shell h0 h1 3 (by decide), d2, d3,
      show ArithmeticFunction.sigma 11 2 = 2049 by decide,
      show ArithmeticFunction.sigma 11 3 = 177148 by decide]
    norm_num
