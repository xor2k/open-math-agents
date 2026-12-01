import OMAStatements.S_arxiv_2405_19506

open MulAction

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p hp W _ _ G
  obtain ⟨x⟩ := ‹Nonempty W›
  have sylow_transitive (hcard : ∃ n : ℕ, Nat.card W = p ^ n)
      (hG : IsPretransitive G W) (P : Sylow p G) :
      IsPretransitive (P : Subgroup G) W := by
    obtain ⟨n, hn⟩ := hcard
    let K := stabilizer G x
    let S : Subgroup G := P
    have hK : K.index = p ^ n := (index_stabilizer_of_transitive G x).trans hn
    -- The index of the intersection is a multiple of the index of the stabilizer.
    have hdvd : p ^ n ∣ K.relIndex S * S.index := by
      rw [← hK, ← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right]
      exact Subgroup.index_dvd_of_le inf_le_left
    have hcop := hp.out.coprime_pow_of_not_dvd (m := n) P.not_dvd_index
    have horbit : K.relIndex S = (orbit S x).ncard := by
      have hstab : K.subgroupOf S = stabilizer S x := by
        ext
        rfl
      rw [Subgroup.relIndex, hstab, index_stabilizer]
    apply (isPretransitive_iff_orbit_eq_univ (G := S) x).2
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, hn]
    apply Nat.le_of_dvd (nonempty_orbit (M := S) x).ncard_pos
    rw [← horbit]
    exact hcop.symm.dvd_of_dvd_mul_right hdvd
  refine ⟨⟨?_, ?_⟩, sylow_transitive⟩
  · rintro ⟨H, hpH, hH⟩
    refine ⟨?_, ⟨?_⟩⟩
    · obtain ⟨n, hn⟩ := hpH.index (stabilizer H x)
      exact ⟨n, (index_stabilizer_of_transitive H x).symm.trans hn⟩
    · intro a b
      obtain ⟨g, hg⟩ := hH.exists_smul_eq a b
      exact ⟨g.val, hg⟩
  · rintro ⟨hcard, hG⟩
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
    exact ⟨P, P.isPGroup', sylow_transitive hcard hG P⟩
