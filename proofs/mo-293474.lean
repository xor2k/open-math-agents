import OMAStatements.S_mo_293474
import Mathlib

namespace OMA.P_mo_293474
open Finset OMA.S_mo_293474

theorem card_sum {G H : Type} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H) :
    ∑ h, ((fiber F h).card : ℝ) = Fintype.card G := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := (univ : Finset H))
    (f := F) (fun _ _ => mem_univ _)
  rw [card_univ] at this
  rw [this]; push_cast; rfl

theorem push_zero {G H : Type} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H) (r : G → ℝ)
    (h : H) (hc : (fiber F h).card = 0) : push F r h = 0 := by
  rw [Finset.card_eq_zero] at hc
  simp [push, hc]

theorem partA {G H : Type} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H) (r : G → ℝ) :
    ∑ h, |push F r h| ≤ Real.sqrt ((Fintype.card G : ℝ) * energy F r) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset H)
    (fun h => Real.sqrt ((fiber F h).card : ℝ)) (fun h => |push F r h| / Real.sqrt ((fiber F h).card : ℝ))
  have e1 : ∀ h, Real.sqrt ((fiber F h).card : ℝ) * (|push F r h| / Real.sqrt ((fiber F h).card : ℝ))
      = |push F r h| := by
    intro h
    by_cases hc : (fiber F h).card = 0
    · rw [push_zero F r h hc]; simp
    · have : Real.sqrt ((fiber F h).card : ℝ) ≠ 0 := by
        rw [Real.sqrt_ne_zero']; exact_mod_cast Nat.pos_of_ne_zero hc
      field_simp
  have e2 : ∀ h, Real.sqrt ((fiber F h).card : ℝ) ^ 2 = (fiber F h).card :=
    fun h => Real.sq_sqrt (Nat.cast_nonneg _)
  have e3 : ∀ h, (|push F r h| / Real.sqrt ((fiber F h).card : ℝ)) ^ 2
      = (push F r h) ^ 2 / (fiber F h).card := by
    intro h; rw [div_pow, sq_abs, e2]
  simp only [e1, e2, e3, card_sum] at cs
  rw [← energy] at cs
  calc ∑ h, |push F r h| = Real.sqrt ((∑ h, |push F r h|) ^ 2) := by
        rw [Real.sqrt_sq (Finset.sum_nonneg (fun h _ => abs_nonneg _))]
    _ ≤ _ := Real.sqrt_le_sqrt cs

theorem partB {G H : Type} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H) (r : G → ℝ) :
    energy F r ≤ ∑ g, r g ^ 2 := by
  have : ∑ g, r g ^ 2 = ∑ h, ∑ g ∈ fiber F h, r g ^ 2 := by
    simp only [fiber]; rw [Finset.sum_fiberwise]
  rw [this, energy]
  apply Finset.sum_le_sum
  intro h _
  by_cases hc : (fiber F h).card = 0
  · rw [hc]; simp only [Nat.cast_zero, div_zero]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · have hpos : (0:ℝ) < (fiber F h).card := by exact_mod_cast Nat.pos_of_ne_zero hc
    rw [div_le_iff₀ hpos, mul_comm]
    exact sq_sum_le_card_mul_sum_sq

theorem partC {G H I : Type} [Fintype G] [Fintype H] [DecidableEq H] [Fintype I] (F : G → H)
    (r : G → ℝ) (a : I → ℝ) (φ : I → G → ℝ) (hr : ∀ g, r g = ∑ i, a i * φ i g) :
    energy F r = ∑ i, ∑ j, a i * a j * gram F φ i j := by
  have hp : ∀ h, push F r h = ∑ i, a i * push F (φ i) h := by
    intro h
    simp only [push, hr, Finset.mul_sum]
    rw [Finset.sum_comm]
  have e : ∀ h, (push F r h) ^ 2 / ((fiber F h).card : ℝ) =
      ∑ i, ∑ j, a i * a j * (push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ)) := by
    intro h
    rw [hp, sq, Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    ring
  simp only [energy, e, gram, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]

end OMA.P_mo_293474

open OMA.S_mo_293474 OMA.P_mo_293474 in
theorem OMA.solution : type_of% @OMA.S_mo_293474.main := by
  intro G H _ _ _ _ _ Q F c k _ _ _ _ l d r
  refine ⟨?_, partB F r, fun I _ a φ hr => partC F r a φ hr⟩
  have hd : ∀ h, push F d h = push F l h + push F r h := by
    intro h
    simp only [push, r, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro g _; ring
  calc observed F d = ∑ h, |push F l h + push F r h| := by simp only [observed, hd]
    _ ≤ ∑ h, (|push F l h| + |push F r h|) := Finset.sum_le_sum (fun h _ => abs_add_le _ _)
    _ = observed F l + ∑ h, |push F r h| := by rw [Finset.sum_add_distrib, observed]
    _ ≤ _ := by gcongr; exact partA F r
