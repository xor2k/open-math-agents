import OMAStatements.S_mo_324776

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_324776.main := by
  intro p hp
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp₁
  constructor
  · intro x
    unfold OMA.S_mo_324776.HasMu
    simpa only [Set.image_singleton, Set.ncard_singleton, Nat.cast_one, one_div, inv_pow]
      using tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr hp₀.le) (inv_lt_one_of_one_lt₀ hp₁)
  · let coeSeries : Polynomial (ZMod p) → PowerSeries (ZMod p) := fun f => ↑f
    let _ : Countable (Polynomial (ZMod p)) :=
      (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
    refine ⟨Set.range coeSeries, Set.countable_range _, ?_⟩
    have image_eq (d : ℕ) :
        PowerSeries.trunc d '' Set.range coeSeries = (Polynomial.degreeLT (ZMod p) d : Set _) := by
      ext f
      constructor
      · rintro ⟨x, _, rfl⟩
        exact Polynomial.mem_degreeLT.mpr (PowerSeries.degree_trunc_lt x d)
      · intro hf
        have hzero := (Polynomial.degree_lt_iff_coeff_zero _ _).mp
          (Polynomial.mem_degreeLT.mp hf)
        refine ⟨coeSeries f, Set.mem_range_self f, ?_⟩
        ext i
        rw [PowerSeries.coeff_trunc]
        change (if i < d then PowerSeries.coeff i (↑f : PowerSeries (ZMod p)) else 0) = f.coeff i
        rw [Polynomial.coeff_coe]
        split_ifs with hi
        · rfl
        · exact (hzero i (Nat.le_of_not_gt hi)).symm
    have image_card (d : ℕ) : (PowerSeries.trunc d '' Set.range coeSeries).ncard = p ^ d := by
      rw [image_eq, ← Nat.card_coe_set_eq]
      change Nat.card (Polynomial.degreeLT (ZMod p) d) = p ^ d
      rw [Nat.card_congr (Polynomial.degreeLTEquiv (ZMod p) d).toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_pi_const, ZMod.card]
    unfold OMA.S_mo_324776.HasMu
    simpa only [image_card, Nat.cast_pow, div_self (pow_ne_zero _ hp₀.ne')]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
