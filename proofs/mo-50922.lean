import OMAStatements.S_mo_50922
import Mathlib

open OMA.S_mo_50922

private theorem mem_roots_iff (x v : ℚ) : x ∈ roots v ↔ x ^ 2 = v := by
  unfold roots
  split_ifs with h
  · rw [Finset.mem_insert, Finset.mem_singleton, ← sq_eq_sq_iff_eq_or_eq_neg, h]
  · simp only [Finset.notMem_empty, false_iff]
    intro hx
    apply h
    simpa only [pow_two] using (Rat.exists_mul_self v).mp ⟨x, by simpa only [pow_two] using hx⟩

private theorem mem_lifts_iff (b C D x y : ℚ) :
    (x, y) ∈ lifts b C D ↔ x ^ 2 = b ^ 2 + D - b ^ 2 * C ∧
      y ^ 2 = b ^ 2 - D - b ^ 2 * C := by
  change (x, y) ∈ roots (b ^ 2 + D - b ^ 2 * C) ×ˢ roots (b ^ 2 - D - b ^ 2 * C) ↔ _
  simp only [Finset.mem_product, mem_roots_iff]

private theorem projection_eq_iff {b C D x y : ℚ} (hb : b ≠ 0) :
    projection b x y = (C, D) ↔
      x ^ 2 = b ^ 2 + D - b ^ 2 * C ∧ y ^ 2 = b ^ 2 - D - b ^ 2 * C := by
  have hb2 : 2 * b ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hb)
  unfold projection
  rw [Prod.mk.injEq, div_eq_iff hb2, div_eq_iff (by norm_num : (2 : ℚ) ≠ 0)]
  constructor
  · rintro ⟨hC, hD⟩
    constructor
    · linear_combination -hC / 2 + hD / 2
    · linear_combination -hC / 2 - hD / 2
  · rintro ⟨hx, hy⟩
    constructor
    · linear_combination -hx - hy
    · linear_combination hx - hy

private theorem surface_iff_conic_of_projection {b C D x y : ℚ} (hb : b ≠ 0)
    (hp : projection b x y = (C, D)) : onSurface b x y ↔ onConic b C D := by
  obtain ⟨hx, hy⟩ := (projection_eq_iff hb).mp hp
  unfold onSurface onConic
  rw [hx, hy]
  constructor <;> intro h <;> linear_combination -h

private theorem lineParam_onConic {b t : ℚ} (hb : b ≠ 0) (ht : t ≠ 0) :
    onConic b (lineParam b t).1 (lineParam b t).2 := by
  unfold onConic lineParam
  dsimp only
  field_simp [hb, ht]
  ring

-- The factor D - b²C gives the parameter, and the other factor gives (1 - b⁴) / t.
private theorem conic_has_parameter {b C D : ℚ} (hb : b ≠ 0) (hb4 : b ^ 4 ≠ 1)
    (hc : onConic b C D) : ∃ t : ℚ, t ≠ 0 ∧ lineParam b t = (C, D) := by
  have hprod : (D + b ^ 2 * C) * (D - b ^ 2 * C) = 1 - b ^ 4 := by
    unfold onConic at hc
    linear_combination hc
  have ht : D - b ^ 2 * C ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact hb4 (sub_eq_zero.mp hprod.symm).symm
  have hdiv : D + b ^ 2 * C = (1 - b ^ 4) / (D - b ^ 2 * C) :=
    (eq_div_iff_mul_eq ht).mpr hprod
  refine ⟨D - b ^ 2 * C, ht, ?_⟩
  have hb2 : 2 * b ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hb)
  unfold lineParam
  rw [← hdiv, Prod.mk.injEq, div_eq_iff hb2, div_eq_iff (by norm_num : (2 : ℚ) ≠ 0)]
  constructor <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_50922.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    unfold onSurface at h
    nlinarith [sq_nonneg (x * y)]
  · intro b x y hb
    unfold onSurface
    rw [hb, mul_one]
    have hfactor : x ^ 2 * y ^ 2 + 1 = x ^ 2 + y ^ 2 ↔ (x ^ 2 - 1) * (y ^ 2 - 1) = 0 := by
      constructor <;> intro h <;> linear_combination h
    rw [hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · intro b C D hb hc x y
    rw [mem_lifts_iff, ← projection_eq_iff hb]
    exact ⟨fun hp => ⟨(surface_iff_conic_of_projection hb hp).mpr hc, hp⟩, And.right⟩
  · intro b x y hb hb4
    constructor
    · intro hs
      let p := projection b x y
      have hp : projection b x y = (p.1, p.2) := rfl
      have hc := (surface_iff_conic_of_projection hb hp).mp hs
      obtain ⟨t, ht, hparam⟩ := conic_has_parameter hb hb4 hc
      refine ⟨t, ht, ?_⟩
      rw [hparam]
      exact (mem_lifts_iff b p.1 p.2 x y).mpr ((projection_eq_iff hb).mp hp)
    · rintro ⟨t, ht, hl⟩
      have hp := (projection_eq_iff hb).mpr ((mem_lifts_iff _ _ _ _ _).mp hl)
      exact (surface_iff_conic_of_projection hb hp).mpr (lineParam_onConic hb ht)
