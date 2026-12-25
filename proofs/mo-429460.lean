import OMAStatements.S_mo_429460

/-!
# Proof for mo-429460
-/

open OMA.S_mo_429460 Polynomial

private lemma exists_X_pow_mul_of_coeff_zero {K : Type} [Field K] :
    ∀ (k : ℕ) (f : K[X]), (∀ i < k, f.coeff i = 0) → ∃ g : K[X], (X : K[X]) ^ k * g = f
  | 0, f, _ => ⟨f, by simp⟩
  | k + 1, f, hf => by
    have h0 : f.coeff 0 = 0 := hf 0 (by omega)
    have hf_eq : f = X * f.divX := by
      have := (Polynomial.X_mul_divX_add f).symm
      rw [h0, map_zero, add_zero] at this
      exact this
    have hdiv : ∀ i < k, f.divX.coeff i = 0 := by
      intro i hi
      rw [Polynomial.coeff_divX]
      exact hf (i + 1) (by omega)
    obtain ⟨g, hg⟩ := exists_X_pow_mul_of_coeff_zero k f.divX hdiv
    refine ⟨g, ?_⟩
    rw [pow_succ', mul_assoc, hg, ← hf_eq]

theorem OMA.solution : type_of% @OMA.S_mo_429460.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Splitting-field criterion
    intro q e hq he hcop
    haveI : NeZero e := ⟨by omega⟩
    let u : (ZMod e)ˣ := ZMod.unitOfCoprime q hcop
    have hq_unit : ((u : (ZMod e)ˣ) : ZMod e) = (q : ZMod e) := by simp [u]
    have hord_pos : 1 ≤ orderOf (q : ZMod e) := by
      have hpos : 0 < orderOf u := orderOf_pos u
      have heq : orderOf (q : ZMod e) = orderOf u := by
        rw [← hq_unit, orderOf_units]
      omega
    have hpow : (q : ZMod e) ^ orderOf (q : ZMod e) = 1 := pow_orderOf_eq_one (q : ZMod e)
    have hge : 1 ≤ q ^ orderOf (q : ZMod e) := Nat.one_le_pow _ _ (by omega)
    have hcast : ((q ^ orderOf (q : ZMod e) - 1 : ℕ) : ZMod e) = 0 := by
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one, hpow, sub_self]
    exact ⟨hord_pos, (ZMod.natCast_eq_zero_iff _ e).mp hcast⟩
  · -- (2) Exact 2-periodic resolution on R = K[x]/(x^p)
    intro K _ p hp
    let I : Ideal K[X] := Ideal.span {(X : K[X]) ^ p}
    let R := K[X] ⧸ I
    let xbar : R := Ideal.Quotient.mk I X
    have hxpow_zero : xbar ^ p = 0 := by
      change Ideal.Quotient.mk I ((X : K[X]) ^ p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hmem_I : ∀ f : K[X], f ∈ I ↔ ∀ i < p, f.coeff i = 0 := by
      intro f
      constructor
      · intro hf
        rw [Ideal.mem_span_singleton] at hf
        rcases hf with ⟨g, rfl⟩
        intro i hi
        rw [Polynomial.coeff_X_pow_mul']
        simp [Nat.not_le.mpr hi]
      · intro hf
        rw [Ideal.mem_span_singleton]
        obtain ⟨g, hg⟩ := exists_X_pow_mul_of_coeff_zero p f hf
        exact ⟨g, hg.symm⟩
    constructor
    · ext r
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      change xbar * Ideal.Quotient.mk I f = 0 ↔
        ∃ s : R, xbar ^ (p - 1) * s = Ideal.Quotient.mk I f
      constructor
      · intro hr
        have hXf : (X : K[X]) * f ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa [xbar, map_mul] using hr
        have hcoeff := (hmem_I (X * f)).mp hXf
        have hf_zero : ∀ i < p - 1, f.coeff i = 0 := by
          intro i hi
          have := hcoeff (i + 1) (by omega)
          simpa [Polynomial.coeff_X_mul] using this
        obtain ⟨g, hg⟩ := exists_X_pow_mul_of_coeff_zero (p - 1) f hf_zero
        refine ⟨Ideal.Quotient.mk I g, ?_⟩
        change Ideal.Quotient.mk I (X ^ (p - 1) * g) = Ideal.Quotient.mk I f
        rw [hg]
      · rintro ⟨s, hs⟩
        rw [← hs]
        change xbar * (xbar ^ (p - 1) * s) = 0
        rw [← mul_assoc, ← pow_succ', show p - 1 + 1 = p by omega, hxpow_zero, zero_mul]
    · ext r
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      change xbar ^ (p - 1) * Ideal.Quotient.mk I f = 0 ↔
        ∃ s : R, xbar * s = Ideal.Quotient.mk I f
      constructor
      · intro hr
        have hXf : (X : K[X]) ^ (p - 1) * f ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa [xbar, map_mul, map_pow] using hr
        have hcoeff := (hmem_I (X ^ (p - 1) * f)).mp hXf
        have hf0 : f.coeff 0 = 0 := by
          have := hcoeff (p - 1) (by omega)
          simpa [Polynomial.coeff_X_pow_mul'] using this
        refine ⟨Ideal.Quotient.mk I f.divX, ?_⟩
        change Ideal.Quotient.mk I (X * f.divX) = Ideal.Quotient.mk I f
        have := (Polynomial.X_mul_divX_add f).symm
        rw [hf0, map_zero, add_zero] at this
        rw [← this]
      · rintro ⟨s, hs⟩
        rw [← hs]
        change xbar ^ (p - 1) * (xbar * s) = 0
        rw [← mul_assoc, ← pow_succ, show p - 1 + 1 = p by omega, hxpow_zero, zero_mul]
  · -- (3) Hom_{KG}(M, N) as intersection of kernels
    intro K G M N _ _ _ _ _ _ ρM ρN f
    constructor
    · intro h g
      rw [LinearMap.mem_ker]
      ext v
      change f (ρM g v) - ρN g (f v) = 0
      rw [h g v, sub_self]
    · intro h g v
      have := h g
      rw [LinearMap.mem_ker] at this
      have hv := congrArg (fun φ : M →ₗ[K] N => φ v) this
      change f (ρM g v) - ρN g (f v) = 0 at hv
      exact sub_eq_zero.mp hv
