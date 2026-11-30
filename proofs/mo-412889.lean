import OMAStatements.S_mo_412889
import Mathlib

/-! Expand both factors as sums over characters. The sum over the group of
`chi(-g) psi(g-h)` equals `psi(-h)` times the sum of the character `psi - chi`, which is the
group order if `chi = psi` and zero otherwise. Then `exp(a) * exp(a) = exp(2a)`. -/

namespace OMA.P412889

lemma key {G : Type*} [AddCommGroup G] [Fintype G] (χ ψ : AddChar G ℂ) (h : G) :
    ∑ g, χ (-g) * ψ (g - h) = if χ = ψ then (Fintype.card G : ℂ) * ψ (-h) else 0 := by
  classical
  have e : ∀ g, χ (-g) * ψ (g - h) = ψ (-h) * (ψ - χ) g := by
    intro g
    rw [AddChar.sub_apply, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, AddChar.sum_eq_ite]
  by_cases hc : χ = ψ
  · simp [hc, mul_comm]
  · have h2 : ¬ ψ - χ = 0 := by rwa [sub_eq_zero, eq_comm]
    simp [hc, h2]

end OMA.P412889

theorem OMA.solution : type_of% @OMA.S_mo_412889.main := by
  classical
  intro G _ _ X h
  unfold OMA.S_mo_412889.tau
  set N : ℂ := (Fintype.card G : ℂ) with hN
  have hN0 : N ≠ 0 := by
    rw [hN]; exact_mod_cast Fintype.card_ne_zero
  set E : AddChar G ℂ → ℂ := fun χ => Complex.exp (∑ s, χ s * X s) with hE
  have step : ∀ g, (1 / N * ∑ χ : AddChar G ℂ, χ (-g) * Complex.exp (∑ s, χ s * X s)) *
      (1 / N * ∑ ψ : AddChar G ℂ, ψ (-(h - g)) * Complex.exp (∑ s, ψ s * X s)) =
      (1 / N) ^ 2 * ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
        (E χ * E ψ) * (χ (-g) * ψ (g - h)) := by
    intro g
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, ← pow_two]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => ?_
    rw [neg_sub]
    simp only [hE]
    ring
  simp_rw [step]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ χ : AddChar G ℂ, ∑ g : G, ∑ ψ : AddChar G ℂ,
      (E χ * E ψ) * (χ (-g) * ψ (g - h)) = E χ * E χ * (N * χ (-h)) := by
    intro χ
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, OMA.P412889.key]
    simp [mul_ite, hN]
  simp_rw [step2]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have : Complex.exp (∑ s, χ s * (2 * X s)) = E χ * E χ := by
    simp only [hE, ← Complex.exp_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this]
  field_simp
