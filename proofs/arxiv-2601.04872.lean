import OMAStatements.S_arxiv_2601_04872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hsurj
  let φ : J →* Γ ⧸ H := (QuotientGroup.mk' H).comp J.subtype
  have hker : φ.ker = (H ⊓ J).subgroupOf J := by
    ext j
    simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hφ_surj : Function.Surjective φ := by
    intro q
    rcases QuotientGroup.mk'_surjective H q with ⟨g, rfl⟩
    rcases hsurj (QuotientGroup.mk' J g) with ⟨h, hh⟩
    have hj : h.val⁻¹ * g ∈ J := by
      rw [← QuotientGroup.eq]
      exact hh
    refine ⟨⟨h.val⁻¹ * g, hj⟩, ?_⟩
    simp only [φ, MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, map_inv]
    have hh1 : QuotientGroup.mk' H h.val = 1 := (QuotientGroup.eq_one_iff _).2 h.2
    rw [hh1, inv_one, one_mul]
  have e : J ⧸ (H ⊓ J).subgroupOf J ≃* Γ ⧸ H :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  rw [Subgroup.index_eq_card, Subgroup.relIndex, Subgroup.index_eq_card]
  exact (Nat.card_congr e.toEquiv).symm
