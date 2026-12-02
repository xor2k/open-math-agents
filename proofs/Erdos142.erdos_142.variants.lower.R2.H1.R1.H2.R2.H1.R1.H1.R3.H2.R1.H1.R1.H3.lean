import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
For each shift, the fourth Fourier moment of the multiplicative derivative bounds its
parallelogram sum in terms of its largest Fourier coefficient. Two applications of
Cauchy–Schwarz and character orthogonality then bound the additive energy of the
graph of the selected frequencies.
-/

namespace Erdos142H3

open Finset
open scoped Classical

variable {p : ℕ} [NeZero p]

-- Character expansions and the graph energy estimate follow
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H1.R2.H2.R1.H2.R1.H3.
private lemma exp_eq_char (a : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar a : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

private lemma cast_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private noncomputable def spectralSum (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) : ℝ :=
  ∑ h : ZMod p,
    ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2

private noncomputable def backwardDerivative (f : ZMod p → ℝ) (u s : ZMod p) : ℝ := f s * f (s - u)

private noncomputable def shiftedSpectrum (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p)
    (u x : ZMod p) : ℂ :=
  ∑ h : ZMod p, (backwardDerivative f u (x + h) : ℂ) * ZMod.stdAddChar (u * ξ h)

private noncomputable def derivativeCorrelation (f : ZMod p → ℝ) (u v : ZMod p) : ℝ :=
  ∑ s : ZMod p, backwardDerivative f u s * backwardDerivative f u (s + v)

private noncomputable def frequencyCorrelation (ξ : ZMod p → ZMod p) (u v : ZMod p) : ℂ :=
  ∑ h : ZMod p, ZMod.stdAddChar (u * (ξ h - ξ (h + v)))

private lemma spectralSum_expand (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    ((spectralSum f ξ : ℝ) : ℂ) =
      ∑ u : ZMod p, ∑ x : ZMod p, (backwardDerivative f u x : ℂ) * shiftedSpectrum f ξ u x := by
  rw [spectralSum, Complex.ofReal_sum]
  simp_rw [cast_norm_sq, map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    sum_mul_sum]
  simp_rw [shiftedSpectrum, mul_sum]
  symm
  rw [sum_comm]
  refine (sum_congr rfl fun x _ => sum_comm).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subLeft x)]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.subLeft_apply, backwardDerivative]
  rw [show x - u + h = x + h - u by ring]
  have hc : (ZMod.stdAddChar (x * ξ h) : ℂ) * ZMod.stdAddChar (-((x - u) * ξ h)) =
      ZMod.stdAddChar (u * ξ h) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  push_cast
  linear_combination (-((f x : ℂ) * f (x + h) * f (x - u) * f (x + h - u))) * hc

private lemma spectralSum_le_norm_sum (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    spectralSum f ξ ≤ ∑ u : ZMod p, ∑ x : ZMod p, ‖shiftedSpectrum f ξ u x‖ := by
  have hS : 0 ≤ spectralSum f ξ := by unfold spectralSum; positivity
  rw [← Real.norm_of_nonneg hS, ← Complex.norm_real, spectralSum_expand]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, backwardDerivative, abs_mul]
  have := mul_le_one₀ (hf x) (abs_nonneg _) (hf (x - u))
  exact mul_le_of_le_one_left (norm_nonneg _) this

private lemma sq_sum_le (a : ZMod p → ZMod p → ℝ) :
    (∑ u : ZMod p, ∑ x : ZMod p, a u x) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ x : ZMod p, a u x ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := fun u => ∑ x, a u x)
  have h2 : ∀ u, (∑ x, a u x) ^ 2 ≤ (p : ℝ) * ∑ x, a u x ^ 2 := fun u => by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := fun x => a u x)
    simpa [ZMod.card] using this
  simp only [card_univ, ZMod.card] at h1
  calc _ ≤ _ := h1
    _ ≤ (p : ℝ) * ∑ u : ZMod p, ((p : ℝ) * ∑ x, a u x ^ 2) := by
        gcongr with u; exact h2 u
    _ = _ := by rw [← mul_sum]; ring

private lemma shiftedSpectrum_expand (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (u : ZMod p) :
    ((∑ x : ZMod p, ‖shiftedSpectrum f ξ u x‖ ^ 2 : ℝ) : ℂ) =
      ∑ v : ZMod p, (derivativeCorrelation f u v : ℂ) * frequencyCorrelation ξ u v := by
  rw [Complex.ofReal_sum]
  simp_rw [cast_norm_sq, shiftedSpectrum, map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    sum_mul_sum]
  simp_rw [derivativeCorrelation, frequencyCorrelation, Complex.ofReal_sum, sum_mul_sum]
  rw [sum_comm]
  symm
  rw [sum_comm]
  refine (sum_congr rfl fun s _ => sum_comm).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight h)]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft h)]
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.subRight_apply, Equiv.coe_addLeft]
  rw [sub_add_cancel, show s - h + (h + v) = s + v by ring]
  have hc : (ZMod.stdAddChar (u * ξ h) : ℂ) * ZMod.stdAddChar (-(u * ξ (h + v))) =
      ZMod.stdAddChar (u * (ξ h - ξ (h + v))) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  push_cast
  linear_combination (-((backwardDerivative f u s : ℂ) * backwardDerivative f u (s + v))) * hc

private lemma cauchy_schwarz (a b : ZMod p → ZMod p → ℝ) :
    (∑ u : ZMod p, ∑ v : ZMod p, a u v * b u v) ^ 2 ≤
      (∑ u : ZMod p, ∑ v : ZMod p, a u v ^ 2) * ∑ u : ZMod p, ∑ v : ZMod p, b u v ^ 2 := by
  have := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p))
    (fun q => a q.1 q.2) (fun q => b q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

private lemma sq_shiftedSpectrum_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    (∑ u : ZMod p, ∑ x : ZMod p, ‖shiftedSpectrum f ξ u x‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 4 * ∑ u : ZMod p, ∑ v : ZMod p, ‖frequencyCorrelation ξ u v‖ ^ 2 := by
  have hT : ∑ u : ZMod p, ∑ x : ZMod p, ‖shiftedSpectrum f ξ u x‖ ^ 2 ≤
      ∑ u : ZMod p, ∑ v : ZMod p, |derivativeCorrelation f u v| * ‖frequencyCorrelation ξ u v‖ := by
    refine sum_le_sum fun u _ => ?_
    rw [← Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ∑ x, ‖shiftedSpectrum f ξ u x‖ ^ 2),
      ← Complex.norm_real, shiftedSpectrum_expand]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun v _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hg : ∀ u s, |backwardDerivative f u s| ≤ 1 := fun u s => by
    rw [backwardDerivative, abs_mul]; exact mul_le_one₀ (hf s) (abs_nonneg _) (hf _)
  have hC : ∀ u v, derivativeCorrelation f u v ^ 2 ≤ (p : ℝ) ^ 2 := fun u v => by
    have h1 : |derivativeCorrelation f u v| ≤ p := by
      rw [derivativeCorrelation]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s : ZMod p, |backwardDerivative f u s * backwardDerivative f u (s + v)| ≤ ∑ s : ZMod p, (1 : ℝ) :=
            sum_le_sum fun s _ => by
              rw [abs_mul]; exact mul_le_one₀ (hg u s) (abs_nonneg _) (hg u _)
        _ = p := by simp [ZMod.card]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hCsum : ∑ u : ZMod p, ∑ v : ZMod p, |derivativeCorrelation f u v| ^ 2 ≤ (p : ℝ) ^ 4 := by
    calc ∑ u : ZMod p, ∑ v : ZMod p, |derivativeCorrelation f u v| ^ 2 ≤ ∑ u : ZMod p, ∑ v : ZMod p, (p : ℝ) ^ 2 :=
          sum_le_sum fun u _ => sum_le_sum fun v _ => by rw [sq_abs]; exact hC u v
      _ = (p : ℝ) ^ 4 := by simp [ZMod.card]; ring
  calc (∑ u : ZMod p, ∑ x : ZMod p, ‖shiftedSpectrum f ξ u x‖ ^ 2) ^ 2
      ≤ (∑ u : ZMod p, ∑ v : ZMod p, |derivativeCorrelation f u v| * ‖frequencyCorrelation ξ u v‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hT 2
    _ ≤ (∑ u : ZMod p, ∑ v : ZMod p, |derivativeCorrelation f u v| ^ 2) * ∑ u : ZMod p, ∑ v : ZMod p, ‖frequencyCorrelation ξ u v‖ ^ 2 :=
        cauchy_schwarz _ _
    _ ≤ (p : ℝ) ^ 4 * ∑ u : ZMod p, ∑ v : ZMod p, ‖frequencyCorrelation ξ u v‖ ^ 2 := by
        gcongr

private lemma sum_frequencyCorrelation_sq (ξ : ZMod p → ZMod p) :
    ∑ u : ZMod p, ∑ v : ZMod p, ‖frequencyCorrelation ξ u v‖ ^ 2 = (p : ℝ) *
      ((univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        ξ t.2.1 + ξ (t.2.2 + t.1) = ξ (t.2.1 + t.1) + ξ t.2.2)).card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum]
  simp_rw [cast_norm_sq, frequencyCorrelation, map_sum, ← AddChar.map_neg_eq_conj, sum_mul_sum,
    ← AddChar.map_add_eq_mul]
  have hw : ∀ u v h h' : ZMod p, u * (ξ h - ξ (h + v)) + -(u * (ξ h' - ξ (h' + v))) =
      u * (ξ h + ξ (h' + v) - (ξ (h + v) + ξ h')) := by intros; ring
  simp_rw [hw]
  rw [sum_comm]
  have h2 : ∀ v : ZMod p, ∑ u : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
      (ZMod.stdAddChar (u * (ξ h + ξ (h' + v) - (ξ (h + v) + ξ h'))) : ℂ) =
      ∑ h : ZMod p, ∑ h' : ZMod p,
        if ξ h + ξ (h' + v) = ξ (h + v) + ξ h' then (p : ℂ) else 0 := by
    intro v
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero]
  simp_rw [h2]
  rw [card_filter]
  push_cast
  simp only [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun h _ =>
    sum_congr rfl fun h' _ => ?_
  split_ifs <;> simp

private lemma parallelogram_card_le (ξ : ZMod p → ZMod p) :
    (univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        ξ t.2.1 + ξ (t.2.2 + t.1) = ξ (t.2.1 + t.1) + ξ t.2.2)).card ≤
      ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card := by
  refine card_le_card_of_injOn (fun t => (t.2.1, t.2.2 + t.1, t.2.1 + t.1, t.2.2)) ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    exact ⟨by ring, ht⟩
  · intro t _ t' _ htt
    simp only [Prod.mk.injEq] at htt
    obtain ⟨h1, h2, h3, h4⟩ := htt
    have e1 : t.1 = t'.1 := by
      have := h3; rw [h1] at this; exact add_left_cancel this
    exact Prod.ext e1 (Prod.ext h1 h4)

private lemma spectralSum_pow_four_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ξ : ZMod p → ZMod p) :
    spectralSum f ξ ^ 4 ≤ (p : ℝ) ^ 9 *
      ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
        q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
        ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) := by
  let T : ℝ := ∑ u : ZMod p, ∑ x : ZMod p, ‖shiftedSpectrum f ξ u x‖ ^ 2
  have hS : 0 ≤ spectralSum f ξ := by unfold spectralSum; positivity
  have hST : spectralSum f ξ ^ 2 ≤ (p : ℝ) ^ 2 * T :=
    (pow_le_pow_left₀ hS (spectralSum_le_norm_sum f hf ξ) 2).trans
      (sq_sum_le (fun u x => ‖shiftedSpectrum f ξ u x‖))
  have hT := sq_shiftedSpectrum_le f hf ξ
  rw [sum_frequencyCorrelation_sq] at hT
  set Q : ℝ := ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
    q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
    ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)
  have hcard : _ ≤ Q := (Nat.cast_le (α := ℝ)).2 (parallelogram_card_le ξ)
  calc spectralSum f ξ ^ 4 = (spectralSum f ξ ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * T) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hST 2
    _ = (p : ℝ) ^ 4 * T ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 * _ := mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * ((p : ℝ) * Q)) := by gcongr
    _ = _ := by ring

-- The cyclic Fourier moment argument follows
-- Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R1.H1.R1.H2.
private lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (ZMod.stdAddChar (x * t) : ℂ) :=
    Finset.sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero

private lemma card_zmod_real : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
  rw [Finset.card_univ, ZMod.card]

private lemma plancherel (c d : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (∑ u : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, (d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (p : ℂ) * ∑ u : ZMod p, ((c u * d u : ℝ) : ℂ) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  have h : ∀ v : ZMod p, ∑ ξ : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ) *
        ((d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (c u : ℂ) * (d v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
    intro v
    rw [← sum_char (u - v), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have h3 : (ZMod.stdAddChar (u * ξ) : ℂ) * ZMod.stdAddChar (-(v * ξ))
        = ZMod.stdAddChar ((u - v) * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (c u : ℂ) * (d v : ℂ) * h3
  simp_rw [h]
  rw [Finset.sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    push_cast
    ring
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ u) h'

private lemma normSq_expand (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        (∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (-(y * ξ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, AddChar.map_neg_eq_conj]

private lemma normSq_fourier (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
  rw [normSq_expand, Finset.mul_sum]
  have h2 : ∀ y : ZMod p, (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        ((a y : ℂ) * ZMod.stdAddChar (-(y * ξ)))
      = ∑ u : ZMod p, ((a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
    intro y
    rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
    have h3 : (ZMod.stdAddChar ((y + u) * ξ) : ℂ) * ZMod.stdAddChar (-(y * ξ))
        = ZMod.stdAddChar (u * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [Equiv.coe_addLeft, Complex.ofReal_mul]
    linear_combination (-(a y : ℂ) * (a (y + u) : ℂ)) * h3
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]

private lemma parseval (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ y : ZMod p, a y ^ 2 := by
  have h : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ y : ZMod p, a y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_expand]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

private lemma fourth_moment (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2
      = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 := by
  have key : ∀ ξ : ZMod p,
      (((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ))) := by
    intro ξ
    have h1 := normSq_fourier a ξ
    have h2 : (starRingEnd ℂ)
          ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ)) := by
      rw [h1, map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, AddChar.map_neg_eq_conj]
    rw [Complex.conj_ofReal] at h2
    rw [← h1, ← h2]
    push_cast
    ring
  have h : ((∑ ξ : ZMod p,
        (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

/-- The `U^2` sum of a function bounded by one is at most `p` times its largest squared Fourier coefficient. -/
private lemma exists_frequency_for_u2 (G : ZMod p → ℝ) (hG : ∀ x, |G x| ≤ 1) :
    ∃ ξ : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
        (G x * G (x + u)) * (G (x + v) * G (x + v + u)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  obtain ⟨ξ, -, hξ⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ⟨0, Finset.mem_univ _⟩
  refine ⟨ξ, ?_⟩
  have h1 : ∀ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
      (G x * G (x + u)) * (G (x + v) * G (x + v + u)) = (∑ y : ZMod p, G y * G (y + u)) ^ 2 := by
    intro u
    rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun v => rfl)
  have h2 := fourth_moment G
  have h3 : ∑ ζ : ZMod p, (‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2) ^ 2 ≤
      ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 *
        ∑ ζ : ZMod p, ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ζ _ => ?_)
    rw [sq (‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (hξ ζ (Finset.mem_univ _)) (sq_nonneg _)
  rw [parseval G] at h3
  have h5 : ∑ y : ZMod p, G y ^ 2 ≤ (p : ℝ) := by
    calc ∑ y : ZMod p, G y ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hG y)
      _ = (p : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_zmod_real]
  have h6 : (p : ℝ) * ∑ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
      (G x * G (x + u)) * (G (x + v) * G (x + v + u)) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) := by
    calc (p : ℝ) * ∑ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
          (G x * G (x + u)) * (G (x + v) * G (x + v + u))
        = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, G y * G (y + u)) ^ 2 := by
          rw [Finset.sum_congr rfl (fun u _ => h1 u)]
      _ = ∑ ζ : ZMod p, (‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2) ^ 2 := h2.symm
      _ ≤ ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 *
            ((p : ℝ) * ∑ y : ZMod p, G y ^ 2) := h3
      _ ≤ ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hp0.le) (sq_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 hp0

end Erdos142H3

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1.H3 := by
  classical
  intro p _ f hf
  let derivative (h x : ZMod p) : ℝ := f x * f (x + h)
  have hderivative (h x : ZMod p) : |derivative h x| ≤ 1 := by
    change |f x * f (x + h)| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h))
  choose ξ hξ using fun h => Erdos142H3.exists_frequency_for_u2 (derivative h) (hderivative h)
  refine ⟨ξ, ?_, ?_⟩ <;> simp only [Erdos142H3.exp_eq_char]
  · rw [sum_comm, mul_sum]
    refine sum_le_sum fun h _ => ?_
    refine le_trans (le_of_eq ?_) (hξ h)
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_
    simp only [derivative]
    rw [show x + v + u = x + u + v by ring,
      show x + v + h = x + h + v by ring,
      show x + u + h = x + h + u by ring,
      show x + u + v + h = x + h + u + v by ring]
    ring
  · change Erdos142H3.spectralSum f ξ ^ 4 ≤ _
    exact Erdos142H3.spectralSum_pow_four_le f hf ξ
