import OMAStatements.S_mo_260661

open OMA.S_mo_260661

private theorem intDegree_pow (a : K) (ha : a ≠ 0) (m : ℕ) :
    (a ^ m).intDegree = (m : ℤ) * a.intDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero m ha) ha, ih,
      Nat.cast_succ, add_mul, one_mul]

private theorem exists_order (n : ℕ) :
    ∃ q : fixedUnits ⧸ restriction.range, orderOf q = 2 ^ n := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L RatFunc.X)
    (pow_pos (by decide : 0 < (2 : ℕ)) n)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0))] at hz
    exact ((map_ne_zero (algebraMap K L)).2 RatFunc.X_ne_zero) hz.symm
  let u : fixedUnits := ⟨Units.mk0 z hz0, by
    intro σ
    change σ z = z
    apply (iterateFrobenius L 2 n).injective
    change (σ z) ^ (2 ^ n) = z ^ (2 ^ n)
    rw [← map_pow, hz, σ.commutes]⟩
  let q := QuotientGroup.mk' restriction.range u
  have hmem (m : ℕ) : q ^ m = 1 ↔ u ^ m ∈ restriction.range := by
    change QuotientGroup.mk' restriction.range u ^ m = 1 ↔ _
    rw [← map_pow]
    exact QuotientGroup.eq_one_iff _
  refine ⟨q, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hmem _).2 ?_)) ?_⟩
  · refine ⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero, Subtype.ext (Units.ext ?_)⟩
    change algebraMap K L RatFunc.X = z ^ (2 ^ n)
    exact hz.symm
  · obtain ⟨a, ha⟩ := (hmem _).1 (pow_orderOf_eq_one q)
    have hval : algebraMap K L (a : K) = z ^ orderOf q :=
      congrArg (fun v : fixedUnits => ((v : Lˣ) : L)) ha
    have hpow : (a : K) ^ (2 ^ n) = (RatFunc.X : K) ^ orderOf q := by
      apply (algebraMap K L).injective
      rw [map_pow, map_pow, hval, ← pow_mul, mul_comm (orderOf q), pow_mul, hz]
    have hdeg := congrArg RatFunc.intDegree hpow
    rw [intDegree_pow _ a.ne_zero, intDegree_pow _ RatFunc.X_ne_zero,
      RatFunc.intDegree_X, mul_one] at hdeg
    exact Int.natCast_dvd_natCast.mp ⟨_, hdeg.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_260661.main := by
  by_contra h
  let hfinite := Finite.of_not_infinite h
  obtain ⟨q, hq⟩ := exists_order (Nat.card (fixedUnits ⧸ restriction.range))
  have hle := orderOf_le_card (x := q)
  rw [hq] at hle
  exact Nat.lt_two_pow_self.not_ge hle
