import OMAStatements.S_arxiv_2311_18050

open scoped BigOperators Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _ hpos S hne γ hγ
  have hγ_ne : γ ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := hne
    simpa [h] using hγ x hx
  let d := B γ γ
  have hd : 0 < d := hpos γ hγ_ne
  change (0 : N) ∈ convexHull ℚ ((-d⁻¹ • γ) +ᵥ (S : Set N)) ↔ _
  rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [vadd_eq_add, add_zero, neg_smul, neg_neg, Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw₀, _, hw⟩
    refine ⟨fun x => d * w x, fun x hx => mul_nonneg hd.le (hw₀ x hx), ?_⟩
    simp_rw [mul_smul, ← Finset.smul_sum]
    rw [hw, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  · rintro ⟨c, hc₀, hc⟩
    have hc_sum : ∑ x ∈ S, c x = d := by
      calc
        ∑ x ∈ S, c x = ∑ x ∈ S, B γ (c x • x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [map_smul, hγ x hx, smul_eq_mul, mul_one]
        _ = B γ (∑ x ∈ S, c x • x) := (map_sum (B γ) _ _).symm
        _ = d := congrArg (B γ) hc
    refine ⟨fun x => d⁻¹ * c x, fun x hx => mul_nonneg (inv_nonneg.mpr hd.le) (hc₀ x hx), ?_, ?_⟩
    · rw [← Finset.mul_sum, hc_sum, inv_mul_cancel₀ hd.ne']
    · simp_rw [mul_smul, ← Finset.smul_sum]
      rw [hc]
