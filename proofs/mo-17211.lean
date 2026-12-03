import OMAStatements.S_mo_17211

/-!
# Witt vectors over perfect rings, quotients by primes, and `𝔽_p`

1. If `k` is a perfect field of characteristic `p`, `W(k)` is a discrete valuation ring.
2. For any perfect `𝔽_p`-algebra `R` and prime ideal `P ⊆ R`, `W(R) → W(R/P)` is surjective
   and `W(R/P)` is an integral domain.
3. For every prime `p`, `W(𝔽_p)` is infinite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_17211.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp k _ _ _
    infer_instance
  · intro p hp R _ _ _ P hP
    have : P.IsPrime := hP
    have : CharP (R ⧸ P) p := by
      refine ⟨fun n => ?_⟩
      constructor
      · intro hn
        by_contra hndvd
        have hcop : Nat.Coprime p n := hp.out.coprime_iff_not_dvd.mpr hndvd
        have hbez : (1 : ℤ) = p * Nat.gcdA p n + n * Nat.gcdB p n := by
          simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p n
        have h1 : (1 : R ⧸ P) = 0 := by
          have hsub : ((p * Nat.gcdA p n + n * Nat.gcdB p n : ℤ) : R ⧸ P) = 0 := by
            push_cast
            have hp0 : (p : R ⧸ P) = 0 := by
              rw [← map_natCast (Ideal.Quotient.mk P) p, CharP.cast_eq_zero R p, map_zero]
            rw [hp0, hn, zero_mul, zero_mul, add_zero]
          rw [← hbez] at hsub
          simpa only [Int.cast_one] using hsub
        exact one_ne_zero h1
      · rintro ⟨k, rfl⟩
        rw [Nat.cast_mul, ← map_natCast (Ideal.Quotient.mk P) p,
          CharP.cast_eq_zero R p, map_zero, zero_mul]
    exact ⟨WittVector.map_surjective _ Ideal.Quotient.mk_surjective, inferInstance⟩
  · intro p _
    refine Infinite.of_injective
      (fun n : ℕ => @WittVector.mk' p (ZMod p) (fun k => if k = n then 1 else 0)) ?_
    intro m n h
    have hm : (@WittVector.mk' p (ZMod p) (fun k => if k = m then 1 else 0)).coeff m =
        (@WittVector.mk' p (ZMod p) (fun k => if k = n then 1 else 0)).coeff m :=
      congrArg (fun x => WittVector.coeff x m) h
    simp only [↓reduceIte] at hm
    by_contra hne
    rw [if_neg hne] at hm
    exact one_ne_zero hm
