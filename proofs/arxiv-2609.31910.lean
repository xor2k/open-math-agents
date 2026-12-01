import OMAStatements.S_arxiv_2609_31910

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  have hfpos : 0 < v f := zero_lt_one.trans hf
  have eval_value (P : F[X]) (hcoeff : ∀ i, v (P.coeff i) ≤ 1)
      (hlead : v P.leadingCoeff = 1) : v (P.eval f) = v f ^ P.natDegree := by
    have htop : v (P.coeff P.natDegree * f ^ P.natDegree) = v f ^ P.natDegree := by
      rw [v.map_mul, v.map_pow, coeff_natDegree, hlead, one_mul]
    rw [eval_eq_sum_range, Finset.sum_range_succ, ← htop]
    apply v.map_add_eq_of_lt_right
    rw [htop]
    apply v.map_sum_lt' (pow_pos hfpos _)
    intro i hi
    rw [v.map_mul, v.map_pow]
    calc
      v (P.coeff i) * v f ^ i ≤ v f ^ i :=
        mul_le_of_le_one_left (pow_nonneg hfpos.le i) (hcoeff i)
      _ < v f ^ P.natDegree := pow_lt_pow_right₀ hf (Finset.mem_range.mp hi)
  constructor
  · intro G H hG hH hGlead hHlead
    rw [v.map_div, eval_value G hG hGlead, eval_value H hH hHlead,
      zpow_sub₀ hfpos.ne']
    simp only [zpow_natCast]
  · intro k _ G hdeg
    have hinj : Function.Injective (algebraMap k F) := (algebraMap k F).injective
    have hval : v (G.aeval f) = v f ^ G.natDegree := by
      rw [← eval_map_algebraMap, ← natDegree_map_eq_of_injective hinj G]
      apply eval_value
      · intro i
        rw [coeff_map]
        exact Valuation.IsTrivialOn.valuation_algebraMap_le_one v _
      · rw [leadingCoeff_map_of_injective hinj]
        exact Valuation.IsTrivialOn.eq_one (v := v) _
          (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hdeg))
    intro hmem
    have hle : v (G.aeval f) ≤ 1 :=
      Valuation.IsTrivialOn.valuation_algebraMap_le_one v (⟨G.aeval f, hmem⟩ : k)
    rw [hval] at hle
    exact (not_lt_of_ge hle) (one_lt_pow₀ hf hdeg.ne')
