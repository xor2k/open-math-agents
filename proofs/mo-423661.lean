import OMAStatements.S_mo_423661
import Mathlib

namespace OMA.Mo423661

private def q (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2

private noncomputable def term (s : ℂ) (p : ℤ × ℤ) : ℂ := (q p : ℂ) ^ (-s)

private lemma q_nonneg (p : ℤ × ℤ) : 0 ≤ q p := by
  unfold q
  positivity

private lemma term_zero {s : ℂ} (hs : 1 < s.re) : term s 0 = 0 := by
  have h : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  simpa [term, q] using Complex.zero_cpow (neg_ne_zero.mpr h)

private lemma term_summable {s : ℂ} (hs : 1 < s.re) : Summable (term s) := by
  have h := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr
    (EisensteinSeries.summable_one_div_norm_rpow (k := 2 * s.re) (by linarith))
  have hnorm (p : ℤ × ℤ) : ‖(finTwoArrowEquiv ℤ).symm p‖ = ‖p‖ := by
    simp [EisensteinSeries.norm_eq_max_natAbs, Prod.norm_def, Int.norm_eq_abs,
      finTwoArrowEquiv_symm_apply, Nat.cast_natAbs, Int.cast_abs]
  have hbound : Summable fun p : ℤ × ℤ => ‖p‖ ^ (-(2 * s.re)) := by
    simpa only [Function.comp_def, hnorm] using h
  refine hbound.of_norm_bounded fun p => ?_
  by_cases hp : p = 0
  · rw [hp, term_zero hs, norm_zero]
    positivity
  have hq : ‖p‖ ^ (2 : ℕ) ≤ q p := by
    rw [Prod.norm_def, Int.norm_eq_abs, Int.norm_eq_abs, q]
    rcases le_total |(p.1 : ℝ)| |(p.2 : ℝ)| with hle | hle
    · rw [max_eq_right hle, sq_abs]
      linarith [sq_nonneg (p.1 : ℝ)]
    · rw [max_eq_left hle, sq_abs]
      linarith [sq_nonneg (p.2 : ℝ)]
  have hn : 0 < ‖p‖ ^ (2 : ℕ) := pow_pos (norm_pos_iff.mpr hp) _
  rw [term, Complex.norm_cpow_eq_rpow_re_of_pos (hn.trans_le hq), Complex.neg_re,
    show -(2 * s.re) = (↑(2 : ℕ) : ℝ) * (-s.re) by push_cast; ring,
    Real.rpow_natCast_mul (norm_nonneg p)]
  exact Real.rpow_le_rpow_of_nonpos hn hq (by linarith)

private lemma term_scale {s : ℂ} {a : ℝ} (ha : 0 ≤ a) {p r : ℤ × ℤ}
    (h : q r = a * q p) : term s r = (a : ℂ) ^ (-s) * term s p := by
  simp only [term, h, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg ha (q_nonneg p) (-s)

private def stretch (p : ℤ × ℤ) : ℤ × ℤ := (2 * p.1, p.2)
private def stretchSwap (p : ℤ × ℤ) : ℤ × ℤ := (p.2, 2 * p.1)
private def diagonal (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, p.1 - p.2)
private def double (p : ℤ × ℤ) : ℤ × ℤ := (2 * p.1, 2 * p.2)

private def firstEven : Set (ℤ × ℤ) := {p | p.1 % 2 = 0}
private def secondEven : Set (ℤ × ℤ) := {p | p.2 % 2 = 0}
private def sameParity : Set (ℤ × ℤ) := {p | p.1 % 2 = p.2 % 2}

private lemma stretch_injective : Function.Injective stretch := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [stretch, Prod.mk.injEq] at h ⊢
  omega

private lemma stretchSwap_injective : Function.Injective stretchSwap := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [stretchSwap, Prod.mk.injEq] at h ⊢
  omega

private lemma diagonal_injective : Function.Injective diagonal := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [diagonal, Prod.mk.injEq] at h ⊢
  omega

private lemma double_injective : Function.Injective double := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [double, Prod.mk.injEq] at h ⊢
  omega

private lemma range_stretch : Set.range stretch = firstEven := by
  ext ⟨a, b⟩
  change (∃ p : ℤ × ℤ, stretch p = (a, b)) ↔ a % 2 = 0
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    simp only [stretch, Prod.mk.injEq] at h
    omega
  · intro h
    refine ⟨(a / 2, b), ?_⟩
    simp only [stretch, Prod.mk.injEq, eq_self, and_true]
    omega

private lemma range_stretchSwap : Set.range stretchSwap = secondEven := by
  ext ⟨a, b⟩
  change (∃ p : ℤ × ℤ, stretchSwap p = (a, b)) ↔ b % 2 = 0
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    simp only [stretchSwap, Prod.mk.injEq] at h
    omega
  · intro h
    refine ⟨(b / 2, a), ?_⟩
    simp only [stretchSwap, Prod.mk.injEq, eq_self, true_and]
    omega

private lemma range_diagonal : Set.range diagonal = sameParity := by
  ext ⟨a, b⟩
  change (∃ p : ℤ × ℤ, diagonal p = (a, b)) ↔ a % 2 = b % 2
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    simp only [diagonal, Prod.mk.injEq] at h
    omega
  · intro h
    refine ⟨((a + b) / 2, (a - b) / 2), ?_⟩
    simp only [diagonal, Prod.mk.injEq]
    omega

private lemma range_double : Set.range double = firstEven ∩ secondEven := by
  ext ⟨a, b⟩
  change (∃ p : ℤ × ℤ, double p = (a, b)) ↔ a % 2 = 0 ∧ b % 2 = 0
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    simp only [double, Prod.mk.injEq] at h
    omega
  · intro h
    refine ⟨(a / 2, b / 2), ?_⟩
    simp only [double, Prod.mk.injEq]
    omega

private lemma tsum_range_indicator {e : ℤ × ℤ → ℤ × ℤ} (he : Function.Injective e)
    (f : ℤ × ℤ → ℂ) : (∑' p, (Set.range e).indicator f p) = ∑' p, f (e p) := by
  rw [← tsum_subtype]
  exact ((Equiv.ofInjective e he).tsum_eq (f ∘ Subtype.val)).symm

/-- Each lattice point lies in one of the three sublattices, or in all three if both
coordinates are even. -/
private lemma indicator_identity (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    firstEven.indicator f p + secondEven.indicator f p + sameParity.indicator f p =
      f p + 2 * (firstEven ∩ secondEven).indicator f p := by
  rcases Int.emod_two_eq_zero_or_one p.1 with h₁ | h₁ <;>
    rcases Int.emod_two_eq_zero_or_one p.2 with h₂ | h₂ <;>
    simp only [Set.indicator, Set.mem_inter_iff, firstEven, secondEven, sameParity,
      Set.mem_ofPred_eq, h₁, h₂] <;> norm_num
  ring

private lemma lattice_identity {s : ℂ} (hs : 1 < s.re) :
    (∑' p, term s (stretch p)) =
      (1 - (2 : ℂ) ^ (-s) + (2 : ℂ) ^ (1 - 2 * s)) / 2 * ∑' p, term s p := by
  let f := term s
  have hf : Summable f := term_summable hs
  have hfirst := hf.indicator firstEven
  have hsecond := hf.indicator secondEven
  have hparity := hf.indicator sameParity
  have hboth := hf.indicator (firstEven ∩ secondEven)
  have hsum :
      (∑' p, firstEven.indicator f p) + (∑' p, secondEven.indicator f p) +
          (∑' p, sameParity.indicator f p) =
        (∑' p, f p) + 2 * (∑' p, (firstEven ∩ secondEven).indicator f p) := by
    rw [← hfirst.tsum_add hsecond, ← (hfirst.add hsecond).tsum_add hparity,
      ← tsum_mul_left, ← hf.tsum_add (hboth.mul_left 2)]
    exact tsum_congr (indicator_identity f)
  rw [← range_double, ← range_stretch, ← range_stretchSwap, ← range_diagonal,
    tsum_range_indicator stretch_injective, tsum_range_indicator stretchSwap_injective,
    tsum_range_indicator diagonal_injective, tsum_range_indicator double_injective] at hsum
  have hswap (p : ℤ × ℤ) : f (stretchSwap p) = f (stretch p) := by
    have h : q (stretchSwap p) = q (stretch p) := by
      exact add_comm _ _
    simp only [f, term, h]
  have hdiagonal (p : ℤ × ℤ) : f (diagonal p) = (2 : ℂ) ^ (-s) * f p := by
    have h : q (diagonal p) = 2 * q p := by
      simp only [diagonal, q, Int.cast_add, Int.cast_sub]
      ring
    exact term_scale (by norm_num) h
  have hdouble (p : ℤ × ℤ) : f (double p) = (4 : ℂ) ^ (-s) * f p := by
    have h : q (double p) = 4 * q p := by
      simp only [double, q, Int.cast_mul, Int.cast_ofNat]
      ring
    exact term_scale (by norm_num) h
  simp_rw [hswap, hdiagonal, hdouble, tsum_mul_left] at hsum
  have hpower : (2 : ℂ) ^ (1 - 2 * s) = 2 * (4 : ℂ) ^ (-s) := by
    have h : (2 : ℂ) ^ (2 * (-s)) = (4 : ℂ) ^ (-s) := by
      have h := Complex.natCast_cpow_natCast_mul 2 2 (-s)
      norm_num at h ⊢
      exact h
    rw [show (1 - 2 * s) = 1 + 2 * (-s) by ring, Complex.cpow_add _ _ (by norm_num),
      Complex.cpow_one, h]
  rw [hpower]
  change (∑' p, f (stretch p)) =
    (1 - (2 : ℂ) ^ (-s) + 2 * (4 : ℂ) ^ (-s)) / 2 * ∑' p, f p
  linear_combination hsum / 2

end OMA.Mo423661

open OMA.Mo423661 in
theorem OMA.solution : type_of% @OMA.S_mo_423661.main := by
  intro s hs
  have hbase (p : ℤ × ℤ) :
      (if p = 0 then (0 : ℂ) else ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) = term s p := by
    split_ifs with hp
    · simpa only [hp] using (term_zero hs).symm
    · push_cast [term, q]
      rfl
  have hstretch (p : ℤ × ℤ) :
      (if p = 0 then (0 : ℂ) else ((4 * p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) =
        term s (stretch p) := by
    split_ifs with hp
    · rw [hp, show stretch 0 = 0 by decide, term_zero hs]
    · push_cast [term, q, stretch]
      congr 1
      ring
  simp_rw [hbase, hstretch]
  exact lattice_identity hs
