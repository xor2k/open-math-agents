import OMAStatements.S_mo_157690

open OMA.S_mo_157690

theorem OMA.solution : type_of% @OMA.S_mo_157690.main := by
  intro n A _ _ x D hx hD hregular
  classical
  let q := quadric x
  let E : Derivation ℂ A A := ∑ i, x i • D i
  have hE (f : A) : E f = euler x D f := by
    change Derivation.coeFnAddMonoidHom (∑ i, x i • D i) f = _
    rw [map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul, euler]
  have hquad (i : Fin n) : D i q = 2 * x i := by
    unfold q quadric
    rw [map_sum, Finset.sum_eq_single i]
    · simp [hx, smul_eq_mul, two_mul]
    · intro j _ hji
      simp [hx, Ne.symm hji]
    · simp
  have hsecond (i : Fin n) (g : A) :
      D i (D i (q * g)) = q * D i (D i g) + 2 * g + 4 * (x i * D i g) := by
    have htwo : D i (2 : A) = 0 := (D i).map_natCast 2
    have hxi : D i (x i) = 1 := by simp [hx]
    rw [Derivation.leibniz, hquad]
    simp only [smul_eq_mul, map_add, Derivation.leibniz, hquad, htwo, hxi]
    ring
  have hcommutator (g : A) : laplacian D (q * g) - q * laplacian D g =
      2 * (n : A) * g + 4 * euler x D g := by
    simp only [laplacian, euler, hsecond, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcomm (i : Fin n) (f : A) : D i (E f) = E (D i f) + D i f := by
    simp only [hE, euler, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => congrArg (x j * ·) (hD i j f))
    · rw [Finset.sum_eq_single i]
      · simp [hx]
      · intro j _ hji
        simp [hx, Ne.symm hji]
      · simp
  have hshift (w : ℂ) (f : A) (hf : E f = w • f) (i : Fin n) :
      E (D i f) = (w - 1) • D i f := by
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, ← hcomm, hf, Derivation.map_smul]
  refine ⟨hcommutator, ?_, ?_⟩
  · intro w f hf
    rw [← hE] at hf ⊢
    simp only [laplacian, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hshift (w - 1) (D i f) (hshift w f hf i) i]
    congr 1
    ring
  · intro f h hf hh heq
    obtain ⟨g, hg⟩ := heq
    let w : ℂ := 2 - (n : ℂ) / 2
    rw [← hE] at hf hh
    change E f = w • f at hf
    change E h = w • h at hh
    have hEq : E q = 2 * q := by
      simp only [hE, euler, hquad]
      rw [show q = ∑ i, x i * x i by rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hdiv : E (q * g) = w • (q * g) := by
      change f - h = q * g at hg
      rw [← hg, map_sub, hf, hh, smul_sub]
    have hgWeight : E g = (w - 2) • g := by
      apply sub_eq_zero.mp
      apply hregular
      change q * (E g - (w - 2) • g) = 0
      rw [mul_sub, sub_eq_zero, sub_smul, mul_sub]
      have htwo : (2 : ℂ) • g = 2 * g := by
        rw [Algebra.smul_def, map_ofNat]
      rw [htwo, eq_sub_iff_add_eq, ← mul_add, mul_smul_comm]
      calc
        q * (E g + 2 * g) = E (q * g) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hEq]
          ring
        _ = w • (q * g) := hdiv
    have hcoeff : 2 * (n : A) + 4 * algebraMap ℂ A (w - 2) = 0 := by
      have hc : 2 * (n : ℂ) + 4 * (w - 2) = 0 := by
        dsimp [w]
        ring
      simpa only [map_add, map_mul, map_ofNat, map_natCast, map_zero]
        using congrArg (algebraMap ℂ A) hc
    refine ⟨laplacian D g, ?_⟩
    have hsub : laplacian D (f - h) = laplacian D f - laplacian D h := by
      simp only [laplacian, map_sub, Finset.sum_sub_distrib]
    rw [← hsub, hg, ← sub_eq_zero, hcommutator, ← hE, hgWeight, Algebra.smul_def,
      ← mul_assoc, ← add_mul, hcoeff, zero_mul]
