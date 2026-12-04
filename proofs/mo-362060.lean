import OMAStatements.S_mo_362060

open OMA.S_mo_362060
open Polynomial

lemma mo362060_values_product (b : Polynomial ℂ) (s : Multiset ℂ) :
    ((s.map fun w => X - C (b.eval w)).prod).Monic ∧
      ((s.map fun w => X - C (b.eval w)).prod).natDegree = s.card ∧
      ∀ t : ℂ, ((s.map fun w => X - C (b.eval w)).prod).eval t ≠ 0 ↔
        ∀ w ∈ s, t ≠ b.eval w := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have ha := monic_X_sub_C (b.eval a)
    refine ⟨ha.mul ih.1, ?_, ?_⟩
    · rw [natDegree_mul ha.ne_zero ih.1.ne_zero, natDegree_X_sub_C, ih.2.1, Nat.add_comm]
    · intro t
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_ne_zero_iff, sub_ne_zero, ih.2.2]
      simp

lemma mo362060_derivative (n m : ℕ) (v : Fin m → ℂ) (z : ℂ)
    (h : m < n) :
    (shiftedPoly n m v z).derivative = X ^ (n - m - 1) * criticalPart n m v := by
  have he : n - m = (n - m - 1) + 1 := by omega
  rw [shiftedPoly, derivative_sub, derivative_C, sub_zero, basePoly, derivative_mul,
    derivative_X_pow, criticalPart]
  conv_lhs =>
    congr
    · skip
    · rw [he, pow_succ]
  ring

lemma mo362060_critical_degree (n m : ℕ) (v : Fin m → ℂ)
    (hm : 0 < m) (hmn : m < n) :
    (criticalPart n m v).natDegree = m := by
  have hMonic : (factors m v).Monic := by
    unfold factors
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (v i)
  have hDeg : (factors m v).natDegree = m := by
    unfold factors
    simp [natDegree_prod, fun i : Fin m => (monic_X_sub_C (v i)).ne_zero]
  have hCoeff : (factors m v).coeff m = 1 := by
    have h : (factors m v).coeff (factors m v).natDegree = 1 := hMonic
    simpa only [hDeg] using h
  have hUpper : (criticalPart n m v).natDegree ≤ m := by
    unfold criticalPart
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans hDeg.le
    · calc
        (X * (factors m v).derivative).natDegree ≤
            (X : Polynomial ℂ).natDegree + (factors m v).derivative.natDegree :=
          natDegree_mul_le
        _ ≤ m := by
          have hd := natDegree_derivative_le (factors m v)
          rw [hDeg] at hd
          simp only [natDegree_X]
          omega
  have hLeading : (criticalPart n m v).coeff m = (n : ℂ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    unfold criticalPart
    rw [coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative, hCoeff]
    rw [Nat.cast_sub hmn.le, Nat.cast_succ]
    ring
  apply le_antisymm hUpper
  apply le_natDegree_of_ne_zero
  rw [hLeading]
  exact Nat.cast_ne_zero.mpr (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_362060.main := by
  intro n m v hm hmn
  have hd := mo362060_critical_degree n m v hm hmn
  have hc : criticalPart n m v ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hd
    omega
  have hs : (criticalPart n m v).Splits :=
    IsAlgClosed.splits (criticalPart n m v)
  have hcard : (criticalPart n m v).roots.card = m := by
    rw [hs.natDegree_eq_card_roots.symm, hd]
  have hp := mo362060_values_product (basePoly n m v) (criticalPart n m v).roots
  refine ⟨hp.1, hp.2.1.trans hcard, ?_⟩
  intro z hz
  change _ ↔ ((criticalPart n m v).roots.map
    (fun w => X - C ((basePoly n m v).eval w))).prod.eval (z ^ n) ≠ 0
  rw [hp.2.2]
  have hroot (w : ℂ) : (shiftedPoly n m v z).IsRoot w ↔
      (basePoly n m v).eval w = z ^ n := by
    simp [IsRoot, shiftedPoly, sub_eq_zero]
  have hdroot (w : ℂ) (hw : (shiftedPoly n m v z).IsRoot w) :
      (shiftedPoly n m v z).derivative.IsRoot w ↔
        (criticalPart n m v).IsRoot w := by
    have hw0 : w ≠ 0 := by
      intro he
      have hh := (hroot w).mp hw
      subst w
      have hpos : n - m ≠ 0 := by omega
      simp [basePoly, zero_pow hpos] at hh
      exact (pow_ne_zero n hz) hh.symm
    simp [IsRoot, mo362060_derivative n m v z hmn, pow_ne_zero _ hw0]
  constructor
  · intro h w hw hvalue
    have hsw := (hroot w).mpr hvalue.symm
    exact h w hsw ((hdroot w hsw).mpr ((mem_roots hc).mp hw))
  · intro h w hw hw'
    exact h w ((mem_roots hc).mpr ((hdroot w hw).mp hw')) ((hroot w).mp hw).symm
