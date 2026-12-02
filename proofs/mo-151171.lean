import OMAStatements.S_mo_151171

open Filter OMA.S_mo_151171

private theorem representationCount_univ_one {n : ℕ} (hn : 0 < n) :
    representationCount Set.univ 1 n = 1 := by
  have hempty :
      {f : Fin 0 → ℕ | Monotone f ∧ Set.range f ⊆ Set.univ ∧ ∑ i, f i = n} = ∅ := by
    ext f
    simp [ne_of_lt hn]
  have hsingle :
      {f : Fin 1 → ℕ | Monotone f ∧ Set.range f ⊆ Set.univ ∧ ∑ i, f i = n} =
        {fun _ => n} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.subset_univ, true_and, Fin.sum_univ_one,
      Set.mem_singleton_iff]
    constructor
    · intro hf
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact hf.2
    · rintro rfl
      exact ⟨monotone_const, rfl⟩
  rw [representationCount, Finset.sum_range_succ, Finset.sum_range_one, hempty, hsingle,
    Set.ncard_empty, Set.ncard_singleton]

/-- The order-one basis `ℕ` has exactly one representation of each positive integer. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151171.main) := by
  intro h
  have hbasis : IsAsymptoticAddBasis Set.univ 1 := by
    apply Eventually.of_forall
    intro n
    exact ⟨fun _ => n, fun _ => Set.mem_univ _, by simp⟩
  obtain ⟨c, hc, hfrequent⟩ := h Set.univ 1 hbasis
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine hfrequent ?_
  filter_upwards [hlog.eventually_ge_atTop (1 / c), eventually_gt_atTop (0 : ℕ)] with n hlarge hn
  rw [representationCount_univ_one hn, Nat.cast_one, not_lt, mul_comm c]
  exact (div_le_iff₀ hc).mp hlarge
