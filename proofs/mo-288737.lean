import OMAStatements.S_mo_288737

/-!
Source: https://mathoverflow.net/questions/288737
Credit: @Kay0k1

Lang torsor mechanism for G_m and G_a: over an algebraically closed field and any q > 1 the maps x -> x^q / x on units and x -> x^q - x on the field are surjective. For q the order of a finite field this is the vanishing of torsors that makes a point presentation of BG_m and BG_a surjective on points over every finite extension. General algebraic stacks, general groups and the existence of a single presentation for all finite fields are not proved.
-/

theorem OMA.solution : type_of% @OMA.S_mo_288737.main := by
  intro K _ _ q hq
  constructor
  · intro a
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (n := q - 1) (by omega)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz
      exact a.ne_zero hz.symm
    refine ⟨Units.mk0 z hz0, ?_⟩
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mul]
    rw [← hz, ← pow_succ]
    congr 1
    omega
  · intro a
    have hdeg : (Polynomial.X ^ q - Polynomial.X - Polynomial.C a : Polynomial K).degree = q := by
      rw [sub_sub, Polynomial.degree_sub_eq_left_of_degree_lt, Polynomial.degree_X_pow]
      rw [Polynomial.degree_X_pow]
      calc (Polynomial.X + Polynomial.C a : Polynomial K).degree ≤ 1 := by
            compute_degree
        _ < q := by exact_mod_cast hq
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.X - Polynomial.C a : Polynomial K)
      (by rw [hdeg]; exact_mod_cast (by omega : q ≠ 0))
    refine ⟨x, ?_⟩
    simp [Polynomial.IsRoot] at hx
    linear_combination hx
