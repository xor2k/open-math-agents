import OMAStatements.S_mo_395670

open Polynomial IntermediateField
open scoped IntermediateField

private abbrev F := ℚ_[3]
private abbrev L := AlgebraicClosure F

private theorem irreducible_binomial {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 3)
    {c : F} (hc : Padic.valuation c = 1) : Irreducible (X ^ n - C c) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C, Finset.mem_Icc]
    omega
  · intro x hx
    have hpow : x ^ n = c := by
      simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hx
    have hval : (n : ℤ) * Padic.valuation x = 1 := by
      rw [← Padic.valuation_pow, hpow, hc]
    interval_cases n <;> norm_num at hval <;> omega

private theorem degree_adjoin {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 3)
    {c : F} (hc : Padic.valuation c = 1) {x : L}
    (hx : x ^ n = algebraMap F L c) : Module.finrank F F⟮x⟯ = n := by
  have hroot : aeval x (X ^ n - C c) = 0 := by
    simp [hx]
  have hmonic := monic_X_pow_sub_C c (show n ≠ 0 by omega)
  have hmin := minpoly.eq_of_irreducible_of_monic (irreducible_binomial hn hn' hc) hroot hmonic
  rw [adjoin.finrank (show IsIntegral F x from ⟨_, hmonic, hroot⟩),
    ← hmin, natDegree_X_pow_sub_C]

private theorem inf_eq_bot_of_degrees {A B : IntermediateField F L}
    (hA : Module.finrank F A = 3) (hB : Module.finrank F B = 2) : A ⊓ B = ⊥ := by
  have h₁ := finrank_dvd_of_le_right (inf_le_left : A ⊓ B ≤ A)
  have h₂ := finrank_dvd_of_le_right (inf_le_right : A ⊓ B ≤ B)
  rw [hA] at h₁
  rw [hB] at h₂
  exact finrank_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd h₁ h₂))

theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  have hpos : Padic.valuation (3 : F) = 1 := Padic.valuation_p
  have hneg : Padic.valuation (-3 : F) = 1 := by
    have hcast : (-3 : F) = ((-(3 : ℚ) : ℚ) : F) := by norm_cast
    rw [hcast, Padic.valuation_ratCast, padicValRat.neg, ← Padic.valuation_ratCast]
    exact hpos
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (3 : L) (n := 3) (by decide)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : L) (n := 2) (by decide)
  let γ : L := α * ((β - 1) / 2)
  have hζ : ((β - 1) / 2) ^ 3 = 1 := by
    rw [div_pow, div_eq_iff (by norm_num : (2 : L) ^ 3 ≠ 0)]
    linear_combination (β - 3) * hβ
  have hγ : γ ^ 3 = 3 := by
    change (α * ((β - 1) / 2)) ^ 3 = 3
    rw [mul_pow, hα, hζ, mul_one]
  have dβ : Module.finrank F F⟮β⟯ = 2 :=
    degree_adjoin (by decide) (by decide) hneg (by simpa only [map_neg, map_ofNat] using hβ)
  have dα : Module.finrank F F⟮α⟯ = 3 :=
    degree_adjoin (by decide) (by decide) hpos (by simpa only [map_ofNat] using hα)
  have dγ : Module.finrank F F⟮γ⟯ = 3 :=
    degree_adjoin (by decide) (by decide) hpos (by simpa only [map_ofNat] using hγ)
  refine ⟨F⟮β⟯, F⟮α⟯, F⟮γ⟯, dβ, Module.finite_of_finrank_pos (by rw [dα]; decide),
    Module.finite_of_finrank_pos (by rw [dγ]; decide), inf_eq_bot_of_degrees dα dβ,
    inf_eq_bot_of_degrees dγ dβ, ?_, by rw [dα]; decide, by rw [dγ]; decide⟩
  let K := F⟮α⟯ ⊔ F⟮γ⟯
  change F⟮β⟯ ≤ K
  rw [adjoin_simple_le_iff]
  have hαK : α ∈ K := (le_sup_left : F⟮α⟯ ≤ K) (mem_adjoin_simple_self F α)
  have hγK : γ ∈ K := (le_sup_right : F⟮γ⟯ ≤ K) (mem_adjoin_simple_self F γ)
  have hα₀ : α ≠ 0 := by
    intro h
    rw [h] at hα
    norm_num at hα
  have hβ_eq : β = 2 * (γ / α) + 1 := by
    change β = 2 * (α * ((β - 1) / 2) / α) + 1
    rw [mul_comm α, mul_div_cancel_right₀ _ hα₀]
    ring
  rw [hβ_eq]
  exact K.add_mem (K.mul_mem (K.natCast_mem 2) (K.div_mem hγK hαK)) K.one_mem
