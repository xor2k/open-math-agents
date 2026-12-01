import OMAStatements.S_mo_381266

open OMA.S_mo_381266

private theorem population_least (a : ℝ) : IsLeast (population a) (a ^ 2 / 2) := by
  constructor
  · -- The quadratic pair attains equality on the diagonal.
    have hquad : StrongConvexOn Set.univ 1 (fun x : ℝ => x ^ 2 / 2) := by
      apply strongConvexOn_iff_convex.mpr
      simpa [Real.norm_eq_abs, sq_abs, div_eq_mul_inv, mul_comm] using
        (convexOn_const (c := (0 : ℝ)) (convex_univ : Convex ℝ (Set.univ : Set ℝ)))
    refine ⟨_, _, hquad, hquad, ?_, ?_⟩
    · intro x y
      nlinarith [sq_nonneg (x - y)]
    · ring
  · rintro w ⟨f, g, _, _, hdual, rfl⟩
    linarith [hdual 0 0, hdual a a, pow_two a]

private theorem empirical_const_least {n : ℕ} (hn : 0 < n) (c : ℝ) :
    IsLeast (empirical (fun _ : Fin n => c) (fun _ => c)) (c ^ 2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · refine ⟨fun _ => c ^ 2, fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · simp [pow_two]
    · simp
    · simp
    · simp [Finset.sum_const, nsmul_eq_mul, hn'.ne', mul_comm (n : ℝ)]
  · rintro w ⟨f, g, df, dg, hdual, _, _, rfl⟩
    -- Summing the diagonal bounds gives a lower bound for the empirical average.
    have hsum : (∑ _ : Fin n, c ^ 2) ≤ ∑ i, (f i + g i) :=
      Finset.sum_le_sum fun i _ => by simpa [pow_two] using hdual i i
    simpa [le_div_iff₀ hn', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_comm (n : ℝ)] using hsum

theorem OMA.solution : type_of% @OMA.S_mo_381266.main := by
  intro n hn B
  let a := 2 * (max B 0 + 1)
  have hnonneg : 0 ≤ max B 0 := le_max_right _ _
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hgap : B < a ^ 2 / 2 := by
    dsimp [a]
    nlinarith [le_max_left B 0, sq_nonneg (max B 0)]
  refine ⟨a, ha, a ^ 2 / 2, 0, a ^ 2, population_least a, ?_,
    empirical_const_least hn a, ?_, ?_⟩
  · simpa using empirical_const_least hn 0
  · simpa using hgap
  · linarith
