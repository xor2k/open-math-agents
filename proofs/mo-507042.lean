import OMAStatements.S_mo_507042

open OMA.S_mo_507042 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_507042.main := by
  have hdef : ∀ n : ℕ, (X - 1) * qInt n = X ^ n - 1 := by
    intro n
    unfold qInt
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  refine ⟨hdef, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold qInt
    rw [eval_finsetSum]
    simp
  · intro m n
    unfold qInt
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, add_comp, mul_add, ih]
      congr 1
      rw [pow_comp, X_comp, ← pow_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_add, add_comm]
  · intro p hp f
    have : Fact p.Prime := ⟨hp⟩
    have hmap : (f.comp (X ^ p) - f ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_pow,
        Polynomial.map_X]
      set g : Polynomial (ZMod p) := f.map (Int.castRingHom (ZMod p))
      have hfrob : g ^ p = g.comp (X ^ p) := by
        induction g using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [add_pow_char, ha, hb, add_comp]
        | monomial k a =>
          rw [← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, ZMod.pow_card,
            mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, mul_comm k p, pow_mul]
      rw [hfrob, sub_self]
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have hi : ((f.comp (X ^ p) - f ^ p).coeff i : ZMod p) = 0 := by
      have := congrArg (fun q => q.coeff i) hmap
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hmul : (X - 1 : Polynomial (ZMod p)) * (qInt p).map (Int.castRingHom (ZMod p)) =
        (X - 1 : Polynomial (ZMod p)) * (X - 1 : Polynomial (ZMod p)) ^ (p - 1) := by
      have h1 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (hdef p)
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_pow] at h1
      rw [h1]
      have hpow : (X - 1 : Polynomial (ZMod p)) * (X - 1) ^ (p - 1) = (X - 1) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel hp.pos]
      rw [hpow, sub_pow_char, one_pow]
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ZMod p)) hmul
