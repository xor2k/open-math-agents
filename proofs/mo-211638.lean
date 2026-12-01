import OMAStatements.S_mo_211638

open OMA.S_mo_211638

theorem OMA.solution : type_of% @OMA.S_mo_211638.main := by
  classical
  have hIdUsual : ContinuousOn (id : ℝ → ℝ) (Set.Icc 0 1) :=
    continuous_id.continuousOn
  have hSquare : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc 0 1) :=
    (continuous_id.pow 2).continuousOn
  rintro ⟨T, hT⟩
  have hIdPL : PLTranslation id := by
    intro R hR
    refine ⟨{(1, 1, 0)}, ?_⟩
    intro t ht x hx
    exact ⟨(1, 1, 0), Finset.mem_singleton_self _, by simp [add_comm]⟩
  have hId : @ContinuousOn ℝ ℝ usual T id (Set.Icc 0 1) :=
    (hT id hIdUsual).2 hIdPL
  have hMaps : Set.MapsTo (fun t : ℝ => t ^ 2) (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro t ht
    refine ⟨sq_nonneg t, ?_⟩
    calc
      t ^ 2 = t * t := pow_two t
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht.2 ht.1
      _ ≤ 1 := by simpa using ht.2
  have hSquarePL := (hT _ hSquare).1
    (@ContinuousOn.comp ℝ ℝ ℝ usual usual T _ _ _ _ hId hSquare hMaps)
  obtain ⟨s, hs⟩ := hSquarePL 1 zero_lt_one
  -- On the slice x = 0 each formula can agree with the square only at its quadratic roots.
  let p (c : ℝ × ℝ × ℝ) : Polynomial ℝ :=
    Polynomial.X ^ 2 - Polynomial.C c.1 * Polynomial.X - Polynomial.C c.2.2
  have hp (c : ℝ × ℝ × ℝ) : p c ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff 2) h
    norm_num [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hcoeff
  let roots := s.biUnion fun c => (p c).roots.toFinset
  have hSubset : Set.Icc (0 : ℝ) 1 ⊆ (roots : Set ℝ) := by
    intro t ht
    obtain ⟨c, hc, he⟩ := hs t ht 0 (by norm_num)
    have hAffine : t ^ 2 = c.1 * t + c.2.2 := by simpa using he
    refine Finset.mem_biUnion.mpr ⟨c, hc, Multiset.mem_toFinset.mpr ?_⟩
    apply (Polynomial.mem_roots (hp c)).2
    change (p c).eval t = 0
    simpa [p, sub_sub] using sub_eq_zero.mpr hAffine
  exact (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1))
    ((Finset.finite_toSet roots).subset hSubset)
