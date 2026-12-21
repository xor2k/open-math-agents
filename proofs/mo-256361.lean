import OMAStatements.S_mo_256361

open Polynomial OMA.S_mo_256361

theorem OMA.solution : type_of% @OMA.S_mo_256361.main := by
  intro R _ _
  have hv : (v : S R) ≠ 0 := X_ne_zero
  have rel (a b : S R) (h : u * a + v * b = 0) :
      ∃ t : S R, a = -v * t ∧ b = u * t := by
    have hc := congrArg (fun p : S R => p.coeff 0) h
    simp only [u, v, coeff_add, coeff_C_mul, coeff_X_mul_zero, add_zero, coeff_zero] at hc
    have ha : v ∣ -a := by
      apply X_dvd_iff.mpr
      rw [coeff_neg, (mul_eq_zero.mp hc).resolve_left X_ne_zero, neg_zero]
    obtain ⟨t, ht⟩ := ha
    have hat : a = -v * t := by linear_combination -ht
    refine ⟨t, hat, mul_left_cancel₀ hv ?_⟩
    rw [hat] at h
    linear_combination h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨C (C r), by simp [diag]⟩
  · intro f
    constructor
    · intro h
      obtain ⟨a, ha⟩ := X_dvd_iff.mpr (show (f.coeff 0).coeff 0 = 0 from h)
      have hd : v ∣ f - u * C a := by
        apply X_dvd_iff.mpr
        rw [coeff_sub, u, coeff_C_mul, coeff_C_zero, ha, sub_self]
      obtain ⟨b, hb⟩ := hd
      exact ⟨C a, b, by rw [← hb, add_sub_cancel]⟩
    · rintro ⟨a, b, rfl⟩
      simp [diag, u, v]
  · intro a b
    refine ⟨rel a b, ?_⟩
    rintro ⟨t, rfl, rfl⟩
    ring
  · intro x y h
    exact mul_left_cancel₀ (neg_ne_zero.mpr hv) (congrArg Prod.fst h)
  · intro a b
    constructor
    · intro h
      obtain ⟨t, ht, ha⟩ := rel b (-a) (by linear_combination h)
      exact ⟨-t, by linear_combination -ha, by linear_combination ht⟩
    · rintro ⟨t, rfl, rfl⟩
      ring
  · rintro ⟨e⟩
    have hz (x : R) : (e x).val = 0 :=
      (mul_eq_zero.mp (e x).property.2).resolve_left hv
    exact zero_ne_one (e.injective (Subtype.ext ((hz 0).trans (hz 1).symm)))
