import OMAStatements.S_mo_484851

open scoped SchwartzMap FourierTransform BigOperators
open Asymptotics

private def residueEquiv (N : ℕ) (hN : 0 < N) : Fin N × ℤ ≃ ℤ :=
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  { toFun := fun (a, m) => (a : ℤ) + (N : ℤ) * m
    invFun := fun n =>
      (⟨(n % (N : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg n hN'.ne')).2 (Int.emod_lt_of_pos n hN')⟩,
        n / (N : ℤ))
    left_inv := by
      rintro ⟨a, m⟩
      have ha₀ : (0 : ℤ) ≤ (a : ℤ) := by positivity
      have haN : (a : ℤ) < (N : ℤ) := by exact_mod_cast a.isLt
      apply Prod.ext
      · apply Fin.ext
        change (((a : ℤ) + (N : ℤ) * m) % (N : ℤ)).toNat = (a : ℕ)
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha₀ haN]
        rfl
      · change ((a : ℤ) + (N : ℤ) * m) / (N : ℤ) = m
        rw [Int.add_mul_ediv_left _ _ hN'.ne', Int.ediv_eq_zero_of_lt ha₀ haN, zero_add]
    right_inv := fun n => by
      change ((n % (N : ℤ)).toNat : ℤ) + (N : ℤ) * (n / (N : ℤ)) = n
      rw [Int.toNat_of_nonneg (Int.emod_nonneg n hN'.ne'), Int.emod_add_mul_ediv] }

private noncomputable def rescale (F : 𝓢(ℝ, ℂ)) (s : ℝ) (hs : s ≠ 0) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 s hs)) F

private theorem rescale_apply (F : 𝓢(ℝ, ℂ)) (s : ℝ) (hs : s ≠ 0) (x : ℝ) :
    rescale F s hs x = F (s * x) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_484851.main := by
  intro q r hq hr b χ F X hX L c f
  have hL : 0 < L := Nat.mul_pos hq hr
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : 0 < c := div_pos hL' hX
  let g : ℤ → ℂ := fun n =>
    if n % (r : ℤ) = b % (r : ℤ) then χ (n : ZMod q) * F (n / X) else 0
  change (∑' n, g n) = _
  have hnorm : Summable (fun n : ℤ => ‖F (n / X)‖) := by
    have h := ((rescale F X⁻¹ (inv_ne_zero hX.ne')).isBigO_cocompact_rpow (-2)).norm_left
    simpa only [Function.comp_def, rescale_apply, div_eq_mul_inv, mul_comm]
      using summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
        (h.comp_tendsto Int.tendsto_coe_cofinite)
  have hg : Summable g := by
    refine hnorm.of_norm_bounded (fun n => ?_)
    dsimp only [g]
    split_ifs
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    · exact (norm_zero (E := ℂ)).le.trans (norm_nonneg _)
  have hg' : Summable (fun p : Fin L × ℤ => g (residueEquiv L hL p)) :=
    hg.comp_injective (residueEquiv L hL).injective
  rw [← (residueEquiv L hL).tsum_eq g, hg'.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmod (m : ℤ) : (a : ℤ) + (L : ℤ) * m ≡ (a : ℤ) [ZMOD (L : ℤ)] :=
    Int.add_mul_emod_self_left _ _ _
  have hqL : (q : ℤ) ∣ (L : ℤ) := by exact_mod_cast (dvd_mul_right q r)
  have hrL : (r : ℤ) ∣ (L : ℤ) := by exact_mod_cast (dvd_mul_left r q)
  have hcond (m : ℤ) : ((a : ℤ) + (L : ℤ) * m) % (r : ℤ) = (a : ℤ) % (r : ℤ) :=
    (hmod m).of_dvd hrL
  have hchar (m : ℤ) : (((a : ℤ) + (L : ℤ) * m : ℤ) : ZMod q) = ((a : ℕ) : ZMod q) := by
    rw [← Int.cast_natCast (R := ZMod q) (a : ℕ), ZMod.intCast_eq_intCast_iff]
    exact (hmod m).of_dvd hqL
  have hscale (m : ℤ) :
      (((a : ℤ) + (L : ℤ) * m : ℤ) : ℝ) / X =
        c * (((a : ℕ) : ℝ) / (L : ℝ) + (m : ℝ)) := by
    push_cast
    dsimp only [c]
    field_simp
  have hPoisson := (rescale F c hc.ne').tsum_eq_tsum_fourier (((a : ℕ) : ℝ) / (L : ℝ))
  change (∑' m : ℤ, F (c * (((a : ℕ) : ℝ) / (L : ℝ) + (m : ℝ)))) =
    (∑' k : ℤ, 𝓕 f k * fourier k ((((a : ℕ) : ℝ) / (L : ℝ)) : UnitAddCircle)) at hPoisson
  simp only [residueEquiv, Equiv.coe_fn_mk, g, hcond, hchar, hscale]
  split_ifs with ha
  · rw [tsum_mul_left, hPoisson]
  · simp
