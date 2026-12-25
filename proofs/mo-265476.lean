import OMAStatements.S_mo_265476
import Mathlib

namespace OMA.P_mo_265476

open OMA.S_mo_265476

end OMA.P_mo_265476

open OMA.P_mo_265476 OMA.S_mo_265476 in
theorem OMA.solution : type_of% @OMA.S_mo_265476.main := by
  intro N e₁ e₂ c t ħ v a₁ a₂ a σ
  have hsu2 : ∀ (x₁ x₂ u₁ u₂ : ℂ), x₁ ≠ 0 → x₂ ≠ 0 → u₁ ≠ u₂ →
      (x₁ + x₂) ^ 2 ≠ (u₁ - u₂) ^ 2 →
      nekrasov1 2 x₁ x₂ ![u₁, u₂] = 2 / (x₁ * x₂ * ((x₁ + x₂) ^ 2 - (u₁ - u₂) ^ 2)) := by
    intro x₁ x₂ u₁ u₂ hx₁ hx₂ hu hsq
    unfold nekrasov1
    rw [Fin.sum_univ_two]
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu
    have hfac1 : u₂ - u₁ + x₁ + x₂ ≠ 0 := by
      intro h; apply hsq; have : x₁ + x₂ = u₁ - u₂ := by linear_combination h
      rw [this]
    have hfac2 : u₁ - u₂ + x₁ + x₂ ≠ 0 := by
      intro h; apply hsq; have : x₁ + x₂ = -(u₁ - u₂) := by linear_combination h
      rw [this]; ring
    have hden : (x₁ + x₂) ^ 2 - (u₁ - u₂) ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
    have hd1 : x₁ * x₂ * ((u₁ - u₂) * (u₂ - u₁ + x₁ + x₂)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx₁ hx₂) (mul_ne_zero hdiff hfac1)
    have hd2 : x₁ * x₂ * ((u₂ - u₁) * (u₁ - u₂ + x₁ + x₂)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx₁ hx₂) (mul_ne_zero (fun h => hdiff (by linear_combination -h)) hfac2)
    field_simp [hx₁, hx₂, hdiff, hfac1, hfac2, hden, hd1, hd2]
    ring
  refine ⟨?_, ?_, ?_, fun hx1 hx2 hu hsq => hsu2 e₁ e₂ a₁ a₂ hx1 hx2 hu hsq, ?_, by decide⟩
  · unfold nekrasov1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; refine Finset.prod_congr rfl fun j _ => by ring
  · unfold nekrasov1
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    congr 2
    have hbij : Finset.univ.erase (σ i) = (Finset.univ.erase i).image σ := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
      constructor
      · intro hk; exact ⟨σ.symm k, fun h => hk (by rw [← h]; simp), by simp⟩
      · rintro ⟨j, hj, rfl⟩ h; exact hj (σ.injective h)
    rw [hbij, Finset.prod_image (fun x _ y _ h => σ.injective h)]
  · intro ht
    unfold nekrasov1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprod : ∏ j ∈ Finset.univ.erase i,
        ((t * a i - t * a j) * (t * a j - t * a i + t * e₁ + t * e₂)) =
        t ^ (2 * (N - 1)) * ∏ j ∈ Finset.univ.erase i,
          ((a i - a j) * (a j - a i + e₁ + e₂)) := by
      have hcard : (Finset.univ.erase i).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      calc ∏ j ∈ Finset.univ.erase i,
            ((t * a i - t * a j) * (t * a j - t * a i + t * e₁ + t * e₂))
          = ∏ j ∈ Finset.univ.erase i,
              (t ^ 2 * ((a i - a j) * (a j - a i + e₁ + e₂))) :=
                Finset.prod_congr rfl fun j _ => by ring
        _ = (∏ _j ∈ Finset.univ.erase i, t ^ 2) *
              ∏ j ∈ Finset.univ.erase i, ((a i - a j) * (a j - a i + e₁ + e₂)) :=
                Finset.prod_mul_distrib
        _ = (t ^ 2) ^ (N - 1) *
              ∏ j ∈ Finset.univ.erase i, ((a i - a j) * (a j - a i + e₁ + e₂)) := by
                rw [Finset.prod_const, hcard]
        _ = t ^ (2 * (N - 1)) *
              ∏ j ∈ Finset.univ.erase i, ((a i - a j) * (a j - a i + e₁ + e₂)) := by
                rw [← pow_mul]
    rw [hprod]
    have hpow : t * e₁ * (t * e₂) * (t ^ (2 * (N - 1)) *
        ∏ j ∈ Finset.univ.erase i, ((a i - a j) * (a j - a i + e₁ + e₂))) =
        t ^ (2 * N) * (e₁ * e₂ * ∏ j ∈ Finset.univ.erase i,
          ((a i - a j) * (a j - a i + e₁ + e₂))) := by
      have hN1 : 1 ≤ N := Fin.pos i
      have hexp : t ^ 2 * t ^ (2 * (N - 1)) = t ^ (2 * N) := by
        rw [← pow_add]; congr 1; omega
      calc t * e₁ * (t * e₂) * (t ^ (2 * (N - 1)) *
            ∏ j ∈ Finset.univ.erase i, ((a i - a j) * (a j - a i + e₁ + e₂)))
          = (t ^ 2 * t ^ (2 * (N - 1))) * (e₁ * e₂ *
              ∏ j ∈ Finset.univ.erase i, ((a i - a j) * (a j - a i + e₁ + e₂))) := by ring
        _ = _ := by rw [hexp]
    rw [hpow, mul_inv_rev, mul_comm]
  · intro hħ hv
    have h := hsu2 ħ (-ħ) v (-v) hħ (neg_ne_zero.mpr hħ)
      (fun he => hv (by linear_combination he / 2))
      (by
        intro hsq
        have : (2 * v) ^ 2 = 0 := by linear_combination -hsq
        exact hv (by have := eq_zero_of_pow_eq_zero this; linear_combination this / 2))
    rw [h]
    have hv2 : v ≠ 0 := hv
    field_simp [hħ, hv2]
    ring
