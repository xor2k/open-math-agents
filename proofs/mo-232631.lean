import OMAStatements.S_mo_232631

open OMA.S_mo_232631

private theorem card_le_degree (ρ : Part) : ρ.card ≤ degree ρ := by
  induction ρ using Multiset.induction_on with
  | empty => simp [degree]
  | cons i ρ ih =>
    have hi := i.pos
    simp only [degree, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    omega

private theorem degree_add (ρ ν : Part) : degree (ρ + ν) = degree ρ + degree ν := by
  simp only [degree, Multiset.map_add, Multiset.sum_add]

private theorem z_pos (ρ : Part) : 0 < z ρ := by
  unfold z
  apply Finset.prod_pos
  intro i _
  have hi : 0 < (i : ℚ) := by exact_mod_cast i.pos
  positivity

private theorem scale_pos (ρ : Part) : 0 < scale ρ := by
  unfold scale
  have hz := z_pos ρ
  positivity

private theorem scale_mul_psNorm (α : ℚ) (ρ : Part) :
    scale ρ * psNorm α ρ = (degree ρ).factorial * (2 ^ degree ρ * (α / 2) ^ ρ.card) := by
  have hpow : (2 : ℚ) ^ degree ρ = 2 ^ (degree ρ - ρ.card) * 2 ^ ρ.card := by
    rw [← pow_add, Nat.sub_add_cancel (card_le_degree ρ)]
  unfold scale psNorm
  rw [hpow, div_pow]
  field_simp [(z_pos ρ).ne']

private theorem scale_psNorm_ratio (α : ℚ) (hα : α ≠ 0) (ρ ν : Part) :
    (scale (ρ + ν) * psNorm α (ρ + ν)) / (scale ν * psNorm α ν) =
      ((degree ρ + degree ν).factorial : ℚ) / (degree ν).factorial *
        (2 ^ degree ρ * (α / 2) ^ ρ.card) := by
  rw [scale_mul_psNorm, scale_mul_psNorm, degree_add, Multiset.card_add,
    pow_add (2 : ℚ), pow_add (α / 2)]
  field_simp [hα]

theorem OMA.solution : type_of% @OMA.S_mo_232631.main := by
  intro α hα m k A B hA _ inner outer skew hinner houter hskew ν hν
  have hnorm : psNorm α ν ≠ 0 := mul_ne_zero (z_pos ν).ne' (pow_ne_zero _ hα)
  have hsupport : inner.support = A.support := by
    ext ρ
    simp only [Finsupp.mem_support_iff, hinner, mul_ne_zero_iff]
    exact and_iff_right (scale_pos ρ).ne'
  calc
    skew ν / scale ν = (skew ν * psNorm α ν) / (scale ν * psNorm α ν) :=
      (mul_div_mul_right _ _ hnorm).symm
    _ = ((m + k).factorial : ℚ) / k.factorial *
        ∑ ρ ∈ A.support, scale ρ * A ρ * (2 ^ m * (α / 2) ^ ρ.card * B (ρ + ν)) := by
      rw [hskew ν, hsupport, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [hinner, houter]
      calc
        _ = scale ρ * A ρ * B (ρ + ν) *
            ((scale (ρ + ν) * psNorm α (ρ + ν)) / (scale ν * psNorm α ν)) := by ring
        _ = _ := by
          rw [scale_psNorm_ratio α hα, hA ρ hρ, hν]
          ring
