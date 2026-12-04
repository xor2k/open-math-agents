import OMAStatements.S_mo_130914

open OMA.S_mo_130914

namespace OMA.Mo130914

open MvPolynomial

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def action {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Derivation ℂ (P n) (P n) :=
  ∑ i : Fin n, ∑ j : Fin n, (C (A i j) * X i) • pderiv j

lemma action_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p : P n) :
    action A p = ∑ i : Fin n, ∑ j : Fin n, C (A i j) * X i * pderiv j p := by
  let ev : Derivation ℂ (P n) (P n) →+ P n :=
    { toFun := fun D => D p
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (∑ i : Fin n, ∑ j : Fin n, (C (A i j) * X i) • pderiv j) = _
  simp only [map_sum]
  change (∑ i : Fin n, ∑ j : Fin n, ((C (A i j) * X i) • pderiv j) p) = _
  simp only [Derivation.smul_apply, smul_eq_mul]

lemma action_X {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    action A (X k) = ∑ i : Fin n, C (A i k) * X i := by
  classical
  rw [action_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj h
    simp [pderiv_X, Ne.symm h]
  · simp

noncomputable def rho (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Derivation ℂ (P n) (P n) where
  toFun := action
  map_add' A B := by
    apply Derivation.ext
    intro p
    simp [action_apply, add_mul, Finset.sum_add_distrib, Derivation.add_apply]
  map_smul' c A := by
    apply Derivation.ext
    intro p
    rw [Derivation.smul_apply, action_apply, action_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [Algebra.smul_def]
    simp [Finset.mul_sum, mul_assoc]

lemma derivation_ext_X {n : ℕ} {D E : Derivation ℂ (P n) (P n)}
    (h : ∀ i, D (X i) = E (X i)) : D = E := by
  apply Derivation.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [Derivation.leibniz, hp, h]

lemma derivation_C {n : ℕ} (D : Derivation ℂ (P n) (P n)) (c : ℂ) :
    D (C c) = 0 := by
  change D (algebraMap ℂ (P n) c) = 0
  simp

lemma action_comp_X {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    action A (action B (X k)) = action (A * B) (X k) := by
  rw [action_X B, action_X]
  simp only [map_sum, Derivation.leibniz, derivation_C, smul_eq_mul, mul_zero,
    add_zero, action_X, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma action_inj {n : ℕ} : Function.Injective (@action n) := by
  intro A B h
  ext i j
  have he := congrArg (fun D : Derivation ℂ (P n) (P n) => D (X j)) h
  simp only [action_X] at he
  have hh := congrArg (fun p : P n => pderiv i p) he
  simp only [map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero,
    add_zero] at hh
  have hs (M : Matrix (Fin n) (Fin n) ℂ) :
      ∑ k : Fin n, C (M k j) * pderiv i (X k) = C (M i j) := by
    classical
    rw [Finset.sum_eq_single i]
    · simp
    · intro k hk hki
      simp [pderiv_X, hki]
    · simp
  rw [hs A, hs B] at hh
  exact (C_injective (Fin n) ℂ) hh

end OMA.Mo130914

open OMA.Mo130914

theorem OMA.solution : type_of% @OMA.S_mo_130914.main := by
  intro n hn
  refine ⟨rho n, action_inj, ?_, action_apply⟩
  intro A B
  apply derivation_ext_X
  intro k
  change action (A * B - B * A) (MvPolynomial.X k) =
    action A (action B (MvPolynomial.X k)) - action B (action A (MvPolynomial.X k))
  rw [action_comp_X, action_comp_X]
  change rho n (A * B - B * A) (MvPolynomial.X k) =
    rho n (A * B) (MvPolynomial.X k) - rho n (B * A) (MvPolynomial.X k)
  simp
