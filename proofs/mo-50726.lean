import OMAStatements.S_mo_50726

/-! The overlap function `y/x` has differential `(x + x⁻¹)/2 · dx/y`.
Its `x⁻¹y` coefficient survives Čech coboundaries and vanishes on the kernel of `D`. -/

open OMA.S_mo_50726

private lemma elliptic_cocycle (K : Type) [Field K] [CharZero K] :
    Cyc (⟨Finsupp.single 1 (-(1 / 2 : K)), 0⟩ : L K)
      ⟨Finsupp.single (-1) (1 / 2), 0⟩ ⟨0, Finsupp.single (-1) 1⟩ := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro n hn
    simp [show (1 : ℤ) ≠ n by omega]
  · intro n hn
    simp [show (-1 : ℤ) ≠ n by omega]
  · intro n _
    simp
  · intro n
    by_cases hn : n = 1
    · subst n
      norm_num [D, Finsupp.single_apply]
    by_cases hn' : n = -1
    · subst n
      norm_num [D, Finsupp.single_apply]
    have hshift : (-1 : ℤ) ≠ n - 2 := by omega
    simp [D, Ne.symm hn, Ne.symm hn', hshift]

private lemma closed_second_eq_zero {K : Type} [Field K] [CharZero K] {c : L K}
    (hc : ∀ n, D c n = 0) (i : ℤ) : c.2 i = 0 := by
  by_contra hi
  have hs : c.2.support.Nonempty := ⟨i, Finsupp.mem_support_iff.mpr hi⟩
  let m := c.2.support.max' hs
  have hm : m ∈ c.2.support := Finset.max'_mem _ _
  have hzero : c.2 (m + 2) = 0 := by
    by_contra hne
    have hle : m + 2 ≤ m := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hne)
    omega
  have heq : ((m : K) + 3 / 2) * c.2 m = 0 := by
    simpa [D, hzero] using congrArg Prod.fst (hc (m + 2))
  have hcoef := (mul_eq_zero.mp heq).resolve_right (Finsupp.mem_support_iff.mp hm)
  have hcast : ((2 * m + 3 : ℤ) : K) = 0 := by
    push_cast
    linear_combination 2 * hcoef
  have hint := Int.cast_eq_zero.mp hcast
  omega

theorem OMA.solution : type_of% @OMA.S_mo_50726.main := by
  intro K _ _ _ h
  obtain ⟨_, _, c', a, b, _, hc', ha, hb, _, _, hdiff⟩ :=
    h _ _ _ (elliptic_cocycle K)
  have haCoeff := (ha (-1) (by decide)).2
  have hbCoeff := hb.2 (-1) (by decide)
  have hcoeff := congrArg (fun f : L K => f.2 (-1)) hdiff
  change ((Finsupp.single (-1) 1 - c'.2 : ℤ →₀ K) (-1)) =
    ((b.2 - a.2 : ℤ →₀ K) (-1)) at hcoeff
  simp [haCoeff, hbCoeff, closed_second_eq_zero hc' (-1)] at hcoeff
