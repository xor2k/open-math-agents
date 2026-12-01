import OMAStatements.S_mo_478057

open OMA.S_mo_478057
open MulAction
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_478057.main := by
  intro G _ _ H K
  classical
  let _ := Fintype.ofFinite (G ⧸ K)
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  -- Partition the fixed cosets by their exact stabilizer, then invert on the subgroup lattice.
  have hsum (L : Subgroup G) : mark L K = ∑ M ∈ Finset.Ici L, exactMark M K := by
    unfold mark exactMark
    rw [← Nat.cast_sum]
    congr 1
    simpa only [Finset.mem_Ici] using
      (Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.Ici L)
        (stabilizer G : (G ⧸ K) → Subgroup G)).symm
  have hdual : dualMark H K = exactMark H K :=
    (IncidenceAlgebra.moebius_inversion_top (fun M => exactMark M K) (fun M => mark M K)
      hsum H).symm
  refine ⟨hdual, ?_⟩
  rw [hdual]
  simp only [exactMark, Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff,
    Finset.mem_univ, true_and]
  let base : G ⧸ K := (1 : G)
  have hstab (g : G) :
      stabilizer G (g • base) = K.map (MulAut.conj g).toMonoidHom := by
    simp only [base, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq G base x
    exact ⟨g, (hstab g).symm.trans hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨g • base, (hstab g).trans hg⟩
