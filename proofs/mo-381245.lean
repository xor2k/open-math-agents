import OMAStatements.S_mo_381245

open Polynomial OMA.S_mo_381245

private lemma choose_coefficient (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ a : ℤ_[p], ¬ IsSquare (PadicInt.toZMod a) := by
  have hp' : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact ne_of_gt hp
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare hp'
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) b
  exact ⟨a, hb⟩

private lemma degree_quartic {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : a ≠ 0) :
    (quartic p a).natDegree = 4 := by
  have hdegree := natDegree_C_mul_X_pow 4 a ha
  unfold quartic
  rw [natDegree_add_eq_left_of_natDegree_lt, hdegree]
  rw [natDegree_C, hdegree]
  decide

private lemma separable_quartic {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : a ≠ 0) :
    ((quartic p a).map (algebraMap ℤ_[p] ℚ_[p])).Separable := by
  let A : ℚ_[p] := a
  have hA : A ≠ 0 := PadicInt.coe_ne_zero.mpr ha
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hsep : (X ^ 4 - C (-(A⁻¹ * (p : ℚ_[p]) ^ 2))).Separable :=
    separable_X_pow_sub_C _ (by norm_num) (neg_ne_zero.mpr
      (mul_ne_zero (inv_ne_zero hA) (pow_ne_zero _ hp)))
  have hunit : IsUnit (C A) := (isUnit_iff_ne_zero.mpr hA).map C
  have hscaled := hsep.unit_mul hunit
  rw [map_neg, sub_neg_eq_add, mul_add, ← C_mul, ← mul_assoc, mul_inv_cancel₀ hA, one_mul] at hscaled
  simpa [quartic, PadicInt.algebraMap_apply, A] using hscaled

private lemma zero_residue {p : ℕ} [Fact p.Prime] {a x : ℤ_[p]} {y : ℚ_[p]}
    (ha : ¬ IsSquare (PadicInt.toZMod a))
    (h : ((quartic p a).map (algebraMap ℤ_[p] ℚ_[p])).eval
      (algebraMap ℤ_[p] ℚ_[p] x) = y ^ 2) :
    PadicInt.toZMod x = 0 := by
  let t : ℤ_[p] := a * x ^ 4 + (p : ℤ_[p]) ^ 2
  have ht : (t : ℚ_[p]) = y ^ 2 := by
    simpa [t, quartic, PadicInt.algebraMap_apply] using h
  -- A square in the valuation ring has its square root in the valuation ring.
  have hy : ‖y‖ ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (norm_nonneg y) (by decide : 2 ≠ 0)).mp
    rw [← norm_pow, ← ht, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one t
  let z : ℤ_[p] := ⟨y, hy⟩
  have hz : t = z ^ 2 := Subtype.ext ht
  have hres : PadicInt.toZMod a * PadicInt.toZMod x ^ 4 = PadicInt.toZMod z ^ 2 := by
    simpa [t, ZMod.natCast_self] using congrArg (PadicInt.toZMod (p := p)) hz
  by_contra hx
  apply ha
  refine (isSquare_iff_exists_sq _).mpr ⟨PadicInt.toZMod z / PadicInt.toZMod x ^ 2, ?_⟩
  rw [div_pow, ← pow_mul]
  exact (eq_div_iff (pow_ne_zero 4 hx)).mpr hres

theorem OMA.solution : type_of% @OMA.S_mo_381245.main := by
  intro p inst hp
  obtain ⟨a, ha⟩ := choose_coefficient p hp
  have ha0 : a ≠ 0 := by
    intro h
    exact ha (by simp [h])
  refine ⟨a, ha, degree_quartic ha0, separable_quartic ha0, ?_, ?_⟩
  · simp [quartic]
  · intro x y h
    exact zero_residue ha h
