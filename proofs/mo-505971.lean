import OMAStatements.S_mo_505971

open OMA.S_mo_505971

namespace OMA.S_mo_505971

private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

private lemma mul_apply_two (M N : Mat) (i j : Fin 2) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_two_eq (M : Mat) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

private lemma trace_two_eq (M : Mat) : M.trace = M 0 0 + M 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

private lemma trace_inv_two (B : SL) :
    (↑(B⁻¹) : Mat).trace = (↑B : Mat).trace := by
  let M : Mat := ↑B
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← det_two_eq]
    exact B.property
  let C : SL := ⟨!![M 1 1, -M 0 1; -M 1 0, M 0 0], by
    rw [det_two_eq]
    change M 1 1 * M 0 0 - (- M 0 1) * (- M 1 0) = 1
    linear_combination hd⟩
  have hc : B * C = 1 := by
    apply Subtype.ext
    change M * (C : Mat) = (1 : Mat)
    ext i j
    fin_cases i <;> fin_cases j <;> rw [mul_apply_two]
    · change M 0 0 * M 1 1 + M 0 1 * (-M 1 0) = _
      rw [Matrix.one_apply_eq]
      linear_combination hd
    · change M 0 0 * (-M 0 1) + M 0 1 * M 0 0 = (1 : Mat) 0 1
      rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    · change M 1 0 * M 1 1 + M 1 1 * (-M 1 0) = (1 : Mat) 1 0
      rw [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
    · change M 1 0 * (-M 0 1) + M 1 1 * M 0 0 = _
      rw [Matrix.one_apply_eq]
      linear_combination hd
  have he : B⁻¹ = C := by
    calc
      B⁻¹ = B⁻¹ * 1 := (mul_one _).symm
      _ = B⁻¹ * (B * C) := by rw [hc]
      _ = C := by simp [← mul_assoc]
  rw [he, trace_two_eq, trace_two_eq]
  exact add_comm _ _

private lemma integer_fixed_vector (M : Mat) (ht : M.trace = 2) (hd : M.det = 1) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧
      M 0 0 * x + M 0 1 * y = x ∧ M 1 0 * x + M 1 1 * y = y := by
  rw [trace_two_eq] at ht
  rw [det_two_eq] at hd
  by_cases hb : M 0 1 = 0
  · by_cases ha : M 0 0 = 1
    · have hlast : M 1 1 = 1 := by omega
      refine ⟨0, 1, Or.inr one_ne_zero, ?_, ?_⟩ <;> simp [hb, hlast]
    · refine ⟨M 0 1, 1 - M 0 0, Or.inr (by omega), ?_, ?_⟩
      · ring
      · linear_combination -hd + ht
  · refine ⟨M 0 1, 1 - M 0 0, Or.inl hb, ?_, ?_⟩
    · ring
    · linear_combination -hd + ht

private lemma fixed_first_column (B : SL) (ht : (↑B : Mat).trace = 2) :
    ∃ A : SL, ∀ i : Fin 2, (↑(B * A) : Mat) i 0 = (↑A : Mat) i 0 := by
  let M : Mat := ↑B
  obtain ⟨x, y, hxy, hx, hy⟩ := integer_fixed_vector M ht B.property
  have hg : (↑(Int.gcd x y) : ℤ) ≠ 0 := by
    intro he
    have hgx := Int.gcd_dvd_left x y
    have hgy := Int.gcd_dvd_right x y
    rw [he, zero_dvd_iff] at hgx hgy
    exact hxy.elim (fun h => h hgx) (fun h => h hgy)
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left x y
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right x y
  have hbez := Int.gcd_eq_gcd_ab x y
  have huv : u * Int.gcdA x y + v * Int.gcdB x y = 1 := by
    apply mul_left_cancel₀ hg
    conv_lhs => rw [mul_add, ← mul_assoc, ← mul_assoc, ← hu, ← hv]
    rw [mul_one]
    exact hbez.symm
  have hux : M 0 0 * u + M 0 1 * v = u := by
    apply mul_left_cancel₀ hg
    linear_combination hx - M 0 0 * hu - M 0 1 * hv + hu
  have hvy : M 1 0 * u + M 1 1 * v = v := by
    apply mul_left_cancel₀ hg
    linear_combination hy - M 1 0 * hu - M 1 1 * hv + hv
  let A : SL := ⟨!![u, -Int.gcdB x y; v, Int.gcdA x y], by
    rw [det_two_eq]
    change u * Int.gcdA x y - (-Int.gcdB x y) * v = 1
    linear_combination huv⟩
  refine ⟨A, fun i => ?_⟩
  change (M * (A : Mat)) i 0 = (↑A : Mat) i 0
  rw [mul_apply_two]
  fin_cases i
  · exact hux
  · exact hvy

end OMA.S_mo_505971

theorem OMA.solution : type_of% @OMA.S_mo_505971.main := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro B hB
      change (↑(B⁻¹) : Mat).trace = 2
      rw [trace_inv_two]
      exact hB
    · intro B hB
      change ((↑B : Mat).transpose).trace = 2
      rw [Matrix.trace_transpose]
      exact hB
    · intro A B hB
      change ((↑A : Mat) * (↑B : Mat) * (↑(A⁻¹) : Mat)).trace = 2
      have ha : (↑(A⁻¹) : Mat) * (↑A : Mat) = 1 := by
        change (↑(A⁻¹ * A) : Mat) = (↑(1 : SL) : Mat)
        rw [inv_mul_cancel]
      rw [Matrix.trace_mul_comm, ← mul_assoc, ha, one_mul]
      exact hB
  · intro B hB
    obtain ⟨A, hA⟩ := fixed_first_column B hB
    refine ⟨A, A⁻¹ * (B * A), Or.inl ?_, ?_⟩
    · change ((↑(A⁻¹) : Mat) * (↑(B * A) : Mat)) 1 0 = 0
      rw [mul_apply_two, hA 0, hA 1, ← mul_apply_two]
      change (↑(A⁻¹ * A) : Mat) 1 0 = 0
      rw [inv_mul_cancel]
      exact Matrix.one_apply_ne (by decide)
    · group
