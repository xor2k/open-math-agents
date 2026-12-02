import OMAStatements.S_mo_404602
import Mathlib.Tactic

namespace OMA.P_mo_404602

open S_mo_404602

private def rowSign (r : Fin 4 → ℤ) : ℤ := r 1 * r 2 * r 3

private lemma mul_isSign {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> norm_num [ha, hb]

/-- The product of three signs with sum minus one is one. -/
private lemma product_of_sum_neg_one {a b c : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) (hsum : 1 + a + b + c = 0) :
    a * b * c = 1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    norm_num [ha, hb, hc] at hsum <;> norm_num [ha, hb, hc]

/-- adapted from `corr_self_zero` in Hadamard.HadamardConjecture.variants.first_cases.lean -/
private lemma self_dot (r : Fin 4 → ℤ) (hr : ∀ k, r k = 1 ∨ r k = -1) :
    (∑ k, r k * r k) = 4 := by
  have hs (k : Fin 4) : r k * r k = 1 := by
    rcases hr k with h | h <;> simp [h]
  simp [hs]

private lemma rowSign_eq_of_orthogonal {r s : Fin 4 → ℤ}
    (hr : ∀ k, r k = 1 ∨ r k = -1) (hs : ∀ k, s k = 1 ∨ s k = -1)
    (hr₀ : r 0 = 1) (hs₀ : s 0 = 1) (horth : ∑ k, r k * s k = 0) :
    rowSign r = rowSign s := by
  have hsum : 1 + r 1 * s 1 + r 2 * s 2 + r 3 * s 3 = 0 := by
    simpa only [Fin.sum_univ_four, hr₀, hs₀, one_mul, add_assoc] using horth
  have hprod : rowSign r * rowSign s = 1 := by
    calc
      rowSign r * rowSign s = (r 1 * s 1) * (r 2 * s 2) * (r 3 * s 3) := by
        unfold rowSign
        ring
      _ = 1 := product_of_sum_neg_one (mul_isSign (hr 1) (hs 1))
        (mul_isSign (hr 2) (hs 2)) (mul_isSign (hr 3) (hs 3)) hsum
  have hrSign := mul_isSign (mul_isSign (hr 1) (hr 2)) (hr 3)
  have hsq : rowSign r * rowSign r = 1 := mul_self_eq_one_iff.mpr hrSign
  calc
    rowSign r = rowSign r * (rowSign r * rowSign s) := by rw [hprod, mul_one]
    _ = rowSign s := by rw [← mul_assoc, hsq, one_mul]

/-- The two row sets correspond to the two possible products of the last three entries. -/
private lemma row_mem (r : Fin 4 → ℤ) (hr : ∀ k, r k = 1 ∨ r k = -1) (hr₀ : r 0 = 1) :
    r ∈ (if rowSign r = 1 then rows₁ else rows₂) := by
  have hvec : r = ![1, r 1, r 2, r 3] := by
    funext j
    fin_cases j <;> simp [hr₀]
  have hmem : ![1, r 1, r 2, r 3] ∈ (if rowSign r = 1 then rows₁ else rows₂) := by
    rcases hr 1 with h1 | h1 <;> rcases hr 2 with h2 | h2 <;> rcases hr 3 with h3 | h3 <;>
      norm_num [rowSign, h1, h2, h3, rows₁, rows₂, Finset.mem_insert, Finset.mem_singleton]
  exact Eq.mpr (congrArg (fun x => x ∈ (if rowSign r = 1 then rows₁ else rows₂)) hvec) hmem

end OMA.P_mo_404602

open OMA.S_mo_404602 OMA.P_mo_404602 in
theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X hsign hfirst horth
  have hrowSign (i : Fin 4) : rowSign (X i) = rowSign (X 0) := by
    by_cases hi : i = 0
    · rw [hi]
    · exact rowSign_eq_of_orthogonal (hsign i) (hsign 0) (hfirst i) (hfirst 0) (horth i 0 hi)
  have hcard : (Finset.univ.image X).card = 4 := by
    have hinj : Function.Injective X := by
      intro i j hij
      by_contra hne
      have hz := horth i j hne
      rw [← hij, self_dot (X i) (hsign i)] at hz
      norm_num at hz
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsubset : Finset.univ.image X ⊆ (if rowSign (X 0) = 1 then rows₁ else rows₂) := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
    rw [← hrowSign i]
    exact row_mem (X i) (hsign i) (hfirst i)
  have heq : Finset.univ.image X = (if rowSign (X 0) = 1 then rows₁ else rows₂) := by
    refine Finset.eq_of_subset_of_card_le hsubset ?_
    rw [hcard]
    split <;> decide
  split at heq
  · exact Or.inl heq
  · exact Or.inr heq
