import OMAStatements.S_mo_177761
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K h1
  have hsp : Splits (X ^ Fintype.card K - X : K[X]) := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq K h1]
    simp
  have hgd : gcd f (X ^ Fintype.card K - X) ∣ (X ^ Fintype.card K - X) := gcd_dvd_right _ _
  have hgf : gcd f (X ^ Fintype.card K - X) ∣ f := gcd_dvd_left _ _
  constructor
  · rintro ⟨a, ha⟩
    have h2 : (X - C a : K[X]) ∣ f := dvd_iff_isRoot.mpr ha
    have h3 : (X - C a : K[X]) ∣ (X ^ Fintype.card K - X) := by
      rw [dvd_iff_isRoot]
      simp [FiniteField.pow_card]
    have h4 := dvd_gcd h2 h3
    have h5 : gcd f (X ^ Fintype.card K - X) ≠ 0 := by
      intro h; rw [h] at hgd; exact hne (zero_dvd_iff.mp hgd)
    have := natDegree_le_of_dvd h4 h5
    simp at this
    omega
  · intro h
    have hs := hsp.of_dvd hne hgd
    obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by
      intro hd; have := natDegree_pos_iff_degree_pos.mp h; rw [hd] at this; exact lt_irrefl _ this)
    refine ⟨a, ?_⟩
    obtain ⟨c, hc⟩ := hgf
    rw [hc, eval_mul, ha, zero_mul]
