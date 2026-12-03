import OMAReductions.R_wp_zauner_s_conjecture_R1
import Mathlib

open Complex OMA.S_wp_zauner_s_conjecture
open scoped ComplexConjugate

private theorem displace_apply_char {d : ℕ} [NeZero d] (j k : ZMod d)
    (φ : ZMod d → ℂ) (n : ZMod d) :
    displace d j k φ n = ZMod.stdAddChar (j * (n - k)) * φ (n - k) := by
  rw [displace, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

private theorem conj_stdAddChar {d : ℕ} [NeZero d] (x : ZMod d) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- Translating the summation index reduces the pair of displacements to their difference,
up to a scalar of norm one. -/
private theorem norm_herm_displace {d : ℕ} [NeZero d] (j k p q : ZMod d)
    (φ : ZMod d → ℂ) :
    ‖herm d (displace d j k φ) (displace d p q φ)‖ =
      ‖herm d φ (displace d (p - j) (q - k) φ)‖ := by
  let χ : AddChar (ZMod d) ℂ := ZMod.stdAddChar
  have hnorm : ‖χ (-(j * (q - k)))‖ = 1 := Circle.norm_coe _
  suffices h : herm d (displace d j k φ) (displace d p q φ) =
      χ (-(j * (q - k))) * herm d φ (displace d (p - j) (q - k) φ) by
    rw [h, norm_mul, hnorm, one_mul]
  simp only [herm, displace_apply_char, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight k) _ _ (fun n => ?_)
  have hshift : n - k - (q - k) = n - q := by abel
  simp only [Equiv.subRight_apply, hshift, map_mul, conj_stdAddChar]
  change (χ (-(j * (n - k))) * conj (φ (n - k))) * (χ (p * (n - q)) * φ (n - q)) =
    χ (-(j * (q - k))) * (conj (φ (n - k)) * (χ ((p - j) * (n - q)) * φ (n - q)))
  have hphase : χ (-(j * (n - k))) * χ (p * (n - q)) =
      χ (-(j * (q - k))) * χ ((p - j) * (n - q)) := by
    rw [← χ.map_add_eq_mul, ← χ.map_add_eq_mul]
    congr 1
    ring
  calc
    _ = (χ (-(j * (n - k))) * χ (p * (n - q))) * (conj (φ (n - k)) * φ (n - q)) := by
      ac_rfl
    _ = _ := by rw [hphase]; ac_rfl

private theorem stdAddChar_two_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_pi_mul_I,
    ZMod.val_one'' (by decide : (2 : ℕ) ≠ 1), Nat.cast_one, mul_one]
  congr 1
  ring

private theorem sum_zmod_two (f : ZMod 2 → ℂ) : (∑ i, f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- In dimension two, take the two coordinates to be `x` and `y + i y`, with
`x² = (1 + 1/√3)/2` and `y² = (1 - 1/√3)/4`. -/
private theorem fiducial_two :
    ∃ φ : ZMod 2 → ℂ, herm 2 φ φ = 1 ∧
      ∀ c : ZMod 2 × ZMod 2, c ≠ (0, 0) →
        ‖herm 2 φ (displace 2 c.1 c.2 φ)‖ ^ 2 = 1 / ((2 : ℝ) + 1) := by
  let t : ℝ := Real.sqrt (1 / 3)
  have ht : t ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_le_one : t ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  let x := Real.sqrt ((1 + t) / 2)
  let y := Real.sqrt ((1 - t) / 4)
  have hx : x ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by linarith)
  have hy : y ^ 2 = (1 - t) / 4 := Real.sq_sqrt (by linarith)
  have hnorm : x ^ 2 + 2 * y ^ 2 = 1 := by linarith only [hx, hy]
  have hcross : (2 * x * y) ^ 2 = 1 / 3 := by
    calc
      _ = 4 * x ^ 2 * y ^ 2 := by ring
      _ = 1 / 3 := by rw [hx, hy]; nlinarith only [ht]
  have hdiff : (x ^ 2 - 2 * y ^ 2) ^ 2 = 1 / 3 := by
    rw [show x ^ 2 - 2 * y ^ 2 = t by linarith only [hx, hy], ht]
  let φ : ZMod 2 → ℂ := fun i => if i = 0 then ⟨x, 0⟩ else ⟨y, y⟩
  have hφ0 : φ 0 = Complex.mk x 0 := by simp [φ]
  have hφ1 : φ 1 = Complex.mk y y := by simp [φ, show (1 : ZMod 2) ≠ 0 by decide]
  have hshift : (0 : ZMod 2) - 1 = 1 := by decide
  refine ⟨φ, ?_, ?_⟩
  · apply Complex.ext
    · simp [herm, sum_zmod_two, hφ0, hφ1, Complex.mul_re]
      nlinarith only [hnorm]
    · simp [herm, sum_zmod_two, hφ0, hφ1, Complex.mul_im]
  · have hcases : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rintro ⟨j, k⟩ hc
    rw [show (2 : ℝ) + 1 = 3 by norm_num]
    rcases hcases j with rfl | rfl <;> rcases hcases k with rfl | rfl
    · exact (hc rfl).elim
    · rw [← hcross, Complex.sq_norm, Complex.normSq_apply]
      simp [herm, displace_apply_char, sum_zmod_two, hφ0, hφ1, hshift, Complex.mul_re,
        Complex.mul_im]
      ring
    · rw [← hdiff, Complex.sq_norm, Complex.normSq_apply]
      simp [herm, displace_apply_char, sum_zmod_two, hφ0, hφ1, stdAddChar_two_one,
        Complex.mul_re, Complex.mul_im]
      ring
    · rw [← hcross, Complex.sq_norm, Complex.normSq_apply]
      simp [herm, displace_apply_char, sum_zmod_two, hφ0, hφ1, hshift, stdAddChar_two_one,
        Complex.mul_re, Complex.mul_im]
      ring

theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R1.H1 := by
  intro h d hd hn
  have hex : ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧
      ∀ c : ZMod d × ZMod d, c ≠ (0, 0) →
        ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1) := by
    by_cases hlarge : 3 ≤ d
    · exact h d hlarge
    have htwo : d = 2 := by omega
    subst d
    simpa using fiducial_two
  obtain ⟨φ, hunit, hfid⟩ := hex
  refine ⟨φ, hunit, ?_⟩
  intro a b hab
  rw [norm_herm_displace]
  apply hfid (b.1 - a.1, b.2 - a.2)
  intro heq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
  exact hab (Prod.ext (sub_eq_zero.mp h₁).symm (sub_eq_zero.mp h₂).symm)
