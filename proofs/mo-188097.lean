import OMAStatements.S_mo_188097
import Mathlib.Tactic.Linarith

open OMA.S_mo_188097
open Finset

namespace PowerFamily

variable {g : ℕ} (s : Fin g → ℝ) (w : Fin g → ℤ)

private lemma splitFn (b : Fin g → Bool) (j : Fin g) (y : Fin g → ℝ) (u : ℝ) :
    eigenFn s w b (Function.update y j u) =
      u ^ eigenExp s w b j *
        ∏ i ∈ univ.erase j, y i ^ eigenExp s w b i := by
  unfold eigenFn
  rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_erase.mp hi).1]

private lemma powerODE (x p C : ℝ) (hx : 0 < x) :
    -x ^ 2 * deriv (fun t => deriv (fun u : ℝ => u ^ p * C) t) x =
      p * (1 - p) * (x ^ p * C) := by
  simp only [deriv_mul_const_field, Real.deriv_rpow_const]
  rw [deriv_const_mul _ (Real.hasDerivAt_rpow_const
    (p := p - 1) (Or.inl hx.ne')).differentiableAt, Real.deriv_rpow_const]
  have h : x ^ (p - 1 - 1) * x ^ 2 = x ^ p := by
    rw [← Real.rpow_add_natCast hx.ne']
    norm_num
    ring_nf
  linear_combination -p * (p - 1) * C * h

private lemma isolate (hs : ∀ j, s j - (w j : ℝ) / 2 ≠ 1 / 2)
    (b : Fin g → Bool) (S : Finset (Fin g → Bool)) (hb : b ∉ S)
    (c : (Fin g → Bool) → ℝ)
    (hc : ∀ y : Fin g → ℝ, (∀ i, 0 < y i) →
      ∑ a, c a * eigenFn s w a y = 0)
    (supp : ∀ a, a ≠ b → a ∉ S → c a = 0) : c b = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    have h := hc (fun _ => 1) (fun _ => one_pos)
    rw [sum_eq_single b] at h
    · simpa [eigenFn] using h
    · intro a _ ha
      rw [supp a ha (by simp), zero_mul]
    · simp
  | @insert a S ha ih =>
    obtain ⟨hba, hbS⟩ := not_or.mp (mt mem_insert.mpr hb)
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ a j := by
      by_contra! h
      exact hba (funext h)
    let r := fun d => (2 : ℝ) ^ eigenExp s w d j
    have hr : r b ≠ r a := by
      unfold r
      intro h
      have he := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1)).mp h
      apply hs j
      cases h₁ : b j <;> cases h₂ : a j <;>
        simp [eigenExp, h₁, h₂] at he hj <;> linarith
    have hz : c b * (r b - r a) = 0 := by
      apply ih hbS (fun d => c d * (r d - r a))
      · intro y hy
        let z := Function.update y j (2 * y j)
        have hpos : ∀ i, 0 < z i := by
          intro i
          by_cases hi : i = j
          · subst i
            simpa [z] using mul_pos (two_pos : (0 : ℝ) < 2) (hy j)
          · simpa [z, Function.update_of_ne hi] using hy i
        have scale (d : Fin g → Bool) :
            eigenFn s w d z = r d * eigenFn s w d y := by
          unfold z r
          rw [splitFn, Real.mul_rpow (by norm_num) (hy j).le,
            mul_assoc, ← splitFn, Function.update_eq_self]
        calc
          _ = (∑ d, c d * eigenFn s w d z) -
              (∑ d, c d * eigenFn s w d y) * r a := by
            rw [sum_mul, ← sum_sub_distrib]
            apply sum_congr rfl
            intro d _
            rw [scale]
            ring
          _ = 0 := by rw [hc z hpos, hc y hy, zero_mul, sub_zero]
      · intro d hd hdS
        by_cases h : d = a
        · simp [h]
        · rw [supp d hd (by simp [h, hdS]), zero_mul]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hr)

end PowerFamily

open PowerFamily

theorem OMA.solution : type_of% @OMA.S_mo_188097.main := by
  intro g s w hs
  constructor
  · intro b j y hy
    simp only [splitFn]
    rw [powerODE _ _ _ (hy j)]
    unfold eigenFn
    rw [← mul_prod_erase _ _ (mem_univ j)]
    congr 1
    cases h : b j <;> simp [eigenExp, h] <;> ring
  · intro c hc b
    apply isolate s w hs b (univ.erase b) (by simp) c hc
    intro a ha h
    exact (h (mem_erase.mpr ⟨ha, mem_univ _⟩)).elim
