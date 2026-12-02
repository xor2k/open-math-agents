import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R3_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
The fourth moment counts graph quadruples. Subtracting the contribution from the zero second
frequency and applying Parseval bounds the excess energy by the largest remaining squared coefficient.
-/

namespace OMA

open Real Finset

-- adapted from `phase_eq` in Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H1.lean
private lemma phase_eq {q : ℕ} [Fact q.Prime] (j : ZMod q) :
    Complex.exp (2 * π * Complex.I * ((j.val : ℕ) : ℂ) / (q : ℂ)) = (ZMod.stdAddChar j : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

-- adapted from `orth` in Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H1.lean
private lemma orth {q : ℕ} [Fact q.Prime] (b : ZMod q) :
    ∑ x : ZMod q, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)
  simpa [ZMod.card] using h

-- adapted from `normsq_expand` in Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H1.lean
private lemma normsq_expand {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) (r s : ZMod q) :
    ((‖∑ h : ZMod q, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ : ℝ) : ℂ) ^ 2 =
      ∑ h : ZMod q, ∑ h' : ZMod q,
        (ZMod.stdAddChar (r * (h - h')) : ℂ) * (ZMod.stdAddChar (s * (ξ h - ξ h')) : ℂ) := by
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun h' _ => ?_))
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

-- adapted from `quad` in Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H1.lean
private lemma quad {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) (r s : ZMod q) :
    (∑ h : ZMod q, ∑ h' : ZMod q,
        (ZMod.stdAddChar (r * (h - h')) : ℂ) * (ZMod.stdAddChar (s * (ξ h - ξ h')) : ℂ)) ^ 2 =
      ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
        (ZMod.stdAddChar (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) : ℂ) *
          (ZMod.stdAddChar (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2))) : ℂ) := by
  rw [sq, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

-- adapted from `l4` in Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H1.lean
private lemma l4 : ∀ (q : ℕ) [Fact q.Prime] (ξ : ZMod q → ZMod q),
    ∑ r : ZMod q, ∑ s : ZMod q,
      ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 4 =
    (q : ℝ) ^ 2 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
          ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2)).card : ℕ) : ℝ) := by
  intro q _ ξ
  simp_rw [phase_eq]
  rw [Finset.card_filter]
  apply Complex.ofReal_injective
  push_cast
  rw [Finset.mul_sum]
  have e4 : ∀ z : ℂ, z ^ 4 = (z ^ 2) ^ 2 := fun z => by ring
  simp_rw [e4, normsq_expand, quad]
  have stepA : ∀ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
      (ZMod.stdAddChar (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) : ℂ) *
        (ZMod.stdAddChar (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2))) : ℂ) =
      ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
        (ZMod.stdAddChar (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) : ℂ) *
          (if ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2) = 0 then (q : ℂ) else 0) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finset.mul_sum, orth]
  simp_rw [stepA]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Finset.sum_mul, orth]
  by_cases h1 : t.1 + t.2.1 = t.2.2.1 + t.2.2.2 <;>
    by_cases h2 : ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2 <;>
    simp [h1, h2, sub_eq_zero, sq]
-- adapted from `parseval` in Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H2.lean
private lemma graph_parseval : ∀ (q : ℕ) [Fact q.Prime] (ξ : ZMod q → ZMod q),
    ∑ r : ZMod q, ∑ s : ZMod q,
      ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 =
    (q : ℝ) ^ 3 := by
  intro q _ ξ
  simp_rw [phase_eq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_pow, normsq_expand]
  have step : ∀ r : ZMod q, ∑ s : ZMod q, ∑ h : ZMod q, ∑ h' : ZMod q,
      (ZMod.stdAddChar (r * (h - h')) : ℂ) * (ZMod.stdAddChar (s * (ξ h - ξ h')) : ℂ) =
      ∑ h : ZMod q, ∑ h' : ZMod q, (ZMod.stdAddChar (r * (h - h')) : ℂ) *
        (if ξ h - ξ h' = 0 then (q : ℂ) else 0) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h' _ => ?_)
    rw [← Finset.mul_sum, orth]
  simp_rw [step]
  rw [Finset.sum_comm]
  have step2 : ∀ h : ZMod q, ∑ r : ZMod q, ∑ h' : ZMod q, (ZMod.stdAddChar (r * (h - h')) : ℂ) *
        (if ξ h - ξ h' = 0 then (q : ℂ) else 0) = (q : ℂ) * (q : ℂ) := by
    intro h
    rw [Finset.sum_comm]
    have hin : ∀ h' : ZMod q, ∑ r : ZMod q, (ZMod.stdAddChar (r * (h - h')) : ℂ) *
        (if ξ h - ξ h' = 0 then (q : ℂ) else 0) =
        (if h - h' = 0 then (q : ℂ) else 0) * (if ξ h - ξ h' = 0 then (q : ℂ) else 0) := by
      intro h'
      rw [← Finset.sum_mul, orth]
    simp_rw [hin]
    rw [Finset.sum_eq_single h]
    · simp
    · intro h' _ hne
      have hd : h - h' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      simp [hd]
    · intro hh
      exact absurd (Finset.mem_univ h) hh
  simp_rw [step2]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  push_cast
  simp only [nsmul_eq_mul]
  ring
end OMA

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R3_H2_R1_H2_R1_H4_R1.H1 := by
  intro p _ ξ
  let S (r s : ZMod p) : ℂ :=
    ∑ h : ZMod p, Complex.exp (2 * Real.pi * Complex.I *
      (((r * h + s * ξ h).val : ℕ) : ℂ) / (p : ℂ))
  let E : ℝ := ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
      ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2)).card
  change ∃ r s : ZMod p, s ≠ 0 ∧ E - (p : ℝ) ^ 2 ≤ (p : ℝ) * ‖S r s‖ ^ 2
  let frequencies := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun a => a.2 ≠ 0)
  have mem_frequencies (r s : ZMod p) : (r, s) ∈ frequencies ↔ s ≠ 0 := by
    simp [frequencies]
  have hnonempty : frequencies.Nonempty :=
    ⟨(0, 1), (mem_frequencies 0 1).mpr one_ne_zero⟩
  obtain ⟨⟨r₀, s₀⟩, hmem, hmax⟩ :=
    Finset.exists_max_image frequencies (fun a => ‖S a.1 a.2‖ ^ 2) hnonempty
  let M : ℝ := ‖S r₀ s₀‖ ^ 2
  refine ⟨r₀, s₀, (mem_frequencies r₀ s₀).mp hmem, ?_⟩
  have hrow (r : ZMod p) : S r 0 = if r = 0 then (p : ℂ) else 0 := by
    simp_rw [S, OMA.phase_eq, zero_mul, add_zero]
    rw [← OMA.orth r]
    exact Finset.sum_congr rfl (fun h _ => by rw [mul_comm r h])
  -- adapted from `main` in Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.lean
  have hpointwise (r s : ZMod p) :
      ‖S r s‖ ^ 4 ≤ (if r = 0 then (if s = 0 then (p : ℝ) ^ 4 else 0) else 0) +
        M * ‖S r s‖ ^ 2 := by
    by_cases hs : s = 0
    · subst s
      rw [hrow]
      by_cases hr : r = 0
      · simp only [hr, if_true, Complex.norm_natCast]
        exact le_add_of_nonneg_right (by positivity)
      · simp [hr]
    · have h := hmax (r, s) ((mem_frequencies r s).mpr hs)
      have hm : ‖S r s‖ ^ 2 ≤ M := h
      simp only [hs, if_false, ite_self, zero_add]
      rw [show ‖S r s‖ ^ 4 = ‖S r s‖ ^ 2 * ‖S r s‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (ZMod p))) =>
    Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (ZMod p))) => hpointwise r s
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hfour : ∑ r : ZMod p, ∑ s : ZMod p, ‖S r s‖ ^ 4 = (p : ℝ) ^ 2 * E :=
    OMA.l4 p ξ
  have htwo : ∑ r : ZMod p, ∑ s : ZMod p, ‖S r s‖ ^ 2 = (p : ℝ) ^ 3 :=
    OMA.graph_parseval p ξ
  have htrivial : ∑ r : ZMod p, ∑ s : ZMod p,
      (if r = 0 then (if s = 0 then (p : ℝ) ^ 4 else 0) else 0) = (p : ℝ) ^ 4 := by
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp
    · intro r _ hr
      simp [hr]
    · simp
  rw [hfour, htwo, htrivial] at hsum
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  change E - (p : ℝ) ^ 2 ≤ (p : ℝ) * M
  apply le_of_mul_le_mul_left _ (show 0 < (p : ℝ) ^ 2 by positivity)
  nlinarith only [hsum]
