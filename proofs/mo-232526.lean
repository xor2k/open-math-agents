import OMAStatements.S_mo_232526

/-!
# Local symmetric Nakayama algebras: proofs

Source: https://mathoverflow.net/questions/232526
Credit: @Kay0k1
-/

open OMA.S_mo_232526 Polynomial DirectSum

private lemma span_eq {K : Type} [Field K] (n : ℕ) (p : K[X]) (hp : Irreducible p) (e : ℕ)
    (hdvd : p ^ e ∣ X ^ n) :
    e ≤ n ∧ Ideal.span {p ^ e} = Ideal.span {(X : K[X]) ^ e} := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have hpX : p ∣ X := by
    have h1 : p ∣ X ^ n := (dvd_pow_self p he.ne').trans hdvd
    exact hp.prime.dvd_of_dvd_pow h1
  have hass : Associated p X := (hp.dvd_irreducible_iff_associated irreducible_X).1 hpX
  have hassE : Associated (p ^ e) ((X : K[X]) ^ e) := hass.pow_pow
  refine ⟨?_, Ideal.span_singleton_eq_span_singleton.2 hassE⟩
  have h2 : (X : K[X]) ^ e ∣ X ^ n := hassE.symm.dvd.trans hdvd
  have h3 := natDegree_le_of_dvd h2 (pow_ne_zero n X_ne_zero)
  rwa [natDegree_X_pow, natDegree_X_pow] at h3

private lemma decomp (K : Type) [Field K] (n : ℕ) (M : Type) [AddCommGroup M] [Module K[X] M]
    [Module.Finite K[X] M] (hM : ∀ m : M, (X : K[X]) ^ n • m = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), (∀ i, e i ≤ n) ∧
      Nonempty (M ≃ₗ[K[X]] ⨁ i : ι, K[X] ⧸ Ideal.span {(X : K[X]) ^ e i}) := by
  classical
  have htors : Module.IsTorsion K[X] M := by
    intro m
    exact ⟨⟨X ^ n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n X_ne_zero)⟩, hM m⟩
  obtain ⟨ι, hι, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  have hdvd : ∀ i, p i ^ e i ∣ X ^ n := by
    intro i
    have h0 := hM (φ.symm (DirectSum.of _ i 1))
    rw [← map_smul, LinearEquiv.map_eq_zero_iff, ← DirectSum.of_smul] at h0
    have h1 : (X ^ n : K[X]) • (1 : K[X] ⧸ Submodule.span K[X] {p i ^ e i}) = 0 := by
      have := DFinsupp.single_eq_zero.1 h0
      exact this
    have h1' : Submodule.Quotient.mk (p := K[X] ∙ p i ^ e i) (X ^ n : K[X]) = 0 := by
      rw [← mul_one (X ^ n : K[X]), ← smul_eq_mul, Submodule.Quotient.mk_smul]
      exact h1
    have h2 := (Submodule.Quotient.mk_eq_zero _).1 h1'
    rw [Submodule.mem_span_singleton] at h2
    obtain ⟨c, hc⟩ := h2
    exact ⟨c, by rw [← hc, smul_eq_mul, mul_comm]⟩
  have hspan := fun i => span_eq n (p i) (hp i) (e i) (hdvd i)
  refine ⟨ι, hι, e, fun i => (hspan i).1, ?_⟩
  have ψ : (⨁ i : ι, K[X] ⧸ K[X] ∙ p i ^ e i) ≃ₗ[K[X]]
      (⨁ i : ι, K[X] ⧸ Ideal.span {(X : K[X]) ^ e i}) :=
    DFinsupp.mapRange.linearEquiv fun i => Submodule.quotEquivOfEq _ _ (hspan i).2
  exact ⟨φ.trans ψ⟩

private lemma dim (K : Type) [Field K] (e : ℕ) :
    Module.finrank K (K[X] ⧸ Ideal.span {(X : K[X]) ^ e}) = e := by
  have hf : (X : K[X]) ^ e ≠ 0 := pow_ne_zero e X_ne_zero
  have h := (AdjoinRoot.powerBasis hf).finrank
  rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow] at h
  exact h

private lemma killed (K : Type) [Field K] (n e : ℕ) (he : e ≤ n)
    (m : K[X] ⧸ Ideal.span {(X : K[X]) ^ e}) : (X : K[X]) ^ n • m = 0 := by
  induction m using Submodule.Quotient.induction_on with
  | H a =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right a _ (Ideal.mem_span_singleton.2 (pow_dvd_pow X he))

theorem OMA.solution : type_of% @OMA.S_mo_232526.main :=
  ⟨decomp, dim, killed⟩
