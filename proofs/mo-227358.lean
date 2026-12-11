import OMAStatements.S_mo_227358

namespace MO227358

open OMA.S_mo_227358 Valuation.integer

theorem main_proof : type_of% @OMA.S_mo_227358.main := by
  intro K Γ₀ _ _ v hsc a hdesc _
  refine subsingleton_of_forall_eq 0 fun q => ?_
  induction q using QuotientAddGroup.induction_on with
  | H b =>
    rw [QuotientAddGroup.eq_zero_iff]
    let c := fun n => ∑ k ∈ Finset.range n, ((b k : v.integer) : K)
    let r := fun n => v (a n : K)
    have hmem_le : ∀ {n} {t : v.integer},
        t ∈ Ideal.span {a n} → v (t : K) ≤ v (a n : K) := by
      intro n t ht
      rw [← SetLike.mem_coe, coe_span_singleton_eq_setOfPred_le_v_coe] at ht
      exact ht
    have hc : ∀ n y, y - c n = (y - c (n + 1)) + ((b n : v.integer) : K) := by
      intro n y
      simp only [c, Finset.sum_range_succ]
      ring
    have hnest : ∀ n,
        {y | v (y - c (n + 1)) ≤ r (n + 1)} ⊆ {y | v (y - c n) ≤ r n} := by
      intro n y hy
      change v (y - c (n + 1)) ≤ v (a (n + 1) : K) at hy
      change v (y - c n) ≤ v (a n : K)
      rw [hc]
      exact (v.map_add_le_max' _ _).trans (max_le (hy.trans (hmem_le (hdesc n (Ideal.subset_span rfl)))) (hmem_le (b n).2))
    obtain ⟨y0, hy0⟩ := hsc c r hnest
    have h : ∀ n, v (y0 - c n) ≤ v (a n : K) := Set.mem_iInter.mp hy0
    have hi : ∀ n, y0 - c n ∈ v.integer := fun n =>
      (Valuation.mem_integer_iff _ _).2 ((h n).trans ((Valuation.mem_integer_iff v _).mp (a n).2))
    refine ⟨fun n => ⟨⟨y0 - c n, hi n⟩, ?_⟩, ?_⟩
    · change ⟨y0 - c n, hi n⟩ ∈ (Ideal.span {a n} : Set v.integer)
      rw [coe_span_singleton_eq_setOfPred_le_v_coe]
      exact h n
    · ext n
      change ((y0 - c n) - (y0 - c (n + 1))) = ((b n : v.integer) : K)
      linear_combination hc n y0

end MO227358

theorem OMA.solution : type_of% @OMA.S_mo_227358.main := MO227358.main_proof

