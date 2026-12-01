import OMAStatements.S_mo_477574

open MeasureTheory ProbabilityTheory OMA.S_mo_477574
open scoped ENNReal

/-- The partner map for each of two perfect matchings. -/
private def partner (b : Bool) : Fin 4 → Fin 4 :=
  if b then ![1, 0, 3, 2] else ![2, 3, 0, 1]

private def matching (b : Bool) : SimpleGraph (Fin 4) where
  Adj v w := partner b v = w
  symm := ⟨by
    have hinv : ∀ (c : Bool) (v : Fin 4), partner c (partner c v) = v := by decide
    intro v w h
    subst w
    exact hinv b v⟩
  loopless := ⟨by
    have hfree : ∀ (c : Bool) (v : Fin 4), partner c v ≠ v := by decide
    exact hfree b⟩

private lemma matching_degree (b : Bool) (v : Fin 4) : graphDegree (matching b) v = 1 := by
  have h : (matching b).neighborSet v = {partner b v} := by
    ext w
    change (partner b v = w) ↔ w ∈ ({partner b v} : Set (Fin 4))
    rw [Set.mem_singleton_iff, eq_comm]
  simp [graphDegree, h]

private lemma poisson_gap : poissonMeasure 1 {1} + (1 / 2 : ℝ≥0∞) < 1 := by
  have hexp : Real.exp (-1) < (1 / 2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).2 Real.exp_one_gt_two
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [poissonMeasure_singleton]
  norm_num only [NNReal.coe_one, one_pow, Nat.factorial_one, Nat.cast_one, mul_one, div_one]
  rw [hhalf, ← ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  let coin := PMF.uniformOfFintype Bool
  refine ⟨coin.map matching, ?_, ?_⟩
  · refine ⟨matching false, matching true, ?_, ?_, ?_⟩
    · intro heq
      have hfalse : (matching false).Adj 0 2 := rfl
      have hadj : (matching true).Adj 0 2 := heq ▸ hfalse
      change partner true 0 = 2 at hadj
      exact (by decide : partner true 0 ≠ 2) hadj
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨false, PMF.mem_support_uniformOfFintype _, rfl⟩
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨true, PMF.mem_support_uniformOfFintype _, rfl⟩
  · intro v
    have hd : (coin.map matching).map (graphDegree · v) = PMF.pure 1 := by
      rw [PMF.map_comp]
      have hconst : (graphDegree · v) ∘ matching = Function.const Bool 1 :=
        funext fun b => matching_degree b v
      rw [hconst, PMF.map_const]
    exact ⟨hd, by simpa only [hd, PMF.pure_apply_self] using poisson_gap⟩
