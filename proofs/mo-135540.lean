import OMAStatements.S_mo_135540

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace Proof135540

private theorem padic_val_pos {p : ℕ} [Fact p.Prime] (x : ℤ_[p])
    (hx : (x : ℚ_[p]) ≠ 0) :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] x) < 1 ↔
      0 < (x : ℚ_[p]).valuation := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  change x ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.not_isUnit_iff,
    PadicInt.norm_def, Padic.norm_eq_zpow_neg_valuation hx,
    zpow_lt_one_iff_right₀ hp, neg_lt_zero]

private theorem additive_of_j {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ_[p])
    [W.IsElliptic] [W.IsMinimal ℤ_[p]] (hj : 0 < W.j.valuation)
    (hnd : ¬ (3 : ℤ) ∣ W.j.valuation) : W.HasAdditiveReduction ℤ_[p] := by
  have hj0 : W.j ≠ 0 := by
    intro h
    simp [h] at hj
  have hc : W.c₄ ≠ 0 := fun h => hj0 (W.j_eq_zero h)
  have hd : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hv : W.j.valuation = 3 * W.c₄.valuation - W.Δ.valuation := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
      Padic.valuation_mul (inv_ne_zero hd) (pow_ne_zero _ hc), Padic.valuation_inv,
      Padic.valuation_pow]
    omega
  have hd_nonneg : 0 ≤ W.Δ.valuation := by
    rw [← W.integralModel_Δ_eq ℤ_[p], PadicInt.algebraMap_apply]
    exact PadicInt.valuation_coe_nonneg
  have hd_pos : 0 < W.Δ.valuation := by
    by_contra! h
    apply hnd
    exact ⟨W.c₄.valuation, by omega⟩
  have hc_pos : 0 < W.c₄.valuation := by omega
  rw [WeierstrassCurve.hasAdditiveReduction_iff]
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [← W.integralModel_Δ_eq ℤ_[p]] at hd hd_pos ⊢
    rw [PadicInt.algebraMap_apply] at hd hd_pos
    exact (padic_val_pos _ hd).2 hd_pos
  · rw [← W.integralModel_c₄_eq ℤ_[p]] at hc hc_pos ⊢
    rw [PadicInt.algebraMap_apply] at hc hc_pos
    exact (padic_val_pos _ hc).2 hc_pos

open OMA.S_mo_135540 (fourJ)

private theorem fourJ_valuation {q : ℚ} (hq : q ∈ fourJ) :
    0 < (q : ℚ_[5]).valuation ∧ ¬ (3 : ℤ) ∣ (q : ℚ_[5]).valuation := by
  simp only [fourJ, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rw [Padic.valuation_ratCast]
  rcases hq with rfl | rfl | rfl | rfl
  all_goals decide +kernel

end Proof135540

theorem OMA.solution : type_of% @OMA.S_mo_135540.main := by
  constructor
  · intro p _ W _ _ hj hnd
    exact Proof135540.additive_of_j W hj hnd
  · intro E _ hE L
    obtain ⟨hp, hn⟩ := Proof135540.fourJ_valuation hE
    have hj : L.j = (E.j : ℚ_[5]) := E.map_j (Rat.castHom ℚ_[5])
    have all (C : WeierstrassCurve.VariableChange ℚ_[5])
        (hC : (C • L).IsMinimal ℤ_[5]) : (C • L).HasAdditiveReduction ℤ_[5] := by
      apply Proof135540.additive_of_j
      · rwa [L.variableChange_j C, hj]
      · rwa [L.variableChange_j C, hj]
    obtain ⟨C, hC⟩ := L.exists_isMinimal ℤ_[5]
    exact ⟨⟨C, all C hC⟩, all⟩
