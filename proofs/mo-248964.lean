import OMAStatements.S_mo_248964

open OMA.S_mo_248964

namespace ResidualProof

private theorem finiteKer {G H : Type} [Group G] [Group H] [Finite H]
    (f : G →* H) : Finite (G ⧸ f.ker) :=
  Finite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective

private theorem memResidual {G : Type} [Group G] {g : G} :
    g ∈ finiteResidual G ↔
      ∀ N : Subgroup G, N.Normal → Finite (G ⧸ N) → g ∈ N := by
  simp only [finiteResidual, Subgroup.mem_iInf]

end ResidualProof

open ResidualProof

theorem OMA.solution : type_of% @OMA.S_mo_248964.main := by
  intro G inst
  have hc : (finiteResidual G).Characteristic := by
    apply Subgroup.characteristic_iff_le_comap.mpr
    intro φ g hg
    change φ g ∈ finiteResidual G
    apply memResidual.mpr
    intro N hn hf
    let f := (QuotientGroup.mk' N).comp φ.toMonoidHom
    exact (QuotientGroup.eq_one_iff _).mp
      (show f g = 1 from (memResidual.mp hg) f.ker (by infer_instance) (finiteKer f))
  refine ⟨Subgroup.characteristic_iff_comap_eq.mp hc, inferInstance, ?_⟩
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (finiteResidual G) x
  by_contra hbad
  apply hx
  apply (QuotientGroup.eq_one_iff g).mpr
  apply memResidual.mpr
  intro N hn hf
  have hle : finiteResidual G ≤ (QuotientGroup.mk' N).ker := by
    intro y hy
    exact (QuotientGroup.eq_one_iff y).mpr (memResidual.mp hy N hn hf)
  let f := QuotientGroup.lift (finiteResidual G) (QuotientGroup.mk' N) hle
  exact (QuotientGroup.eq_one_iff g).mp (show f (QuotientGroup.mk' (finiteResidual G) g) = 1 from
    Classical.byContradiction fun h => hbad ⟨f.ker, inferInstance, finiteKer f, h⟩)
