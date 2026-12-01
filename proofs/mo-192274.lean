import OMAStatements.S_mo_192274
import Mathlib

private theorem lcm_filter_two_le (parts : Multiset ℕ)
    (positive : ∀ a ∈ parts, 0 < a) :
    (parts.filter (fun a => 2 ≤ a)).lcm = parts.lcm := by
  apply Nat.dvd_antisymm
  · exact Multiset.lcm_mono (Multiset.filter_subset _ _)
  · apply Multiset.lcm_dvd.mpr
    intro a ha
    by_cases h : 2 ≤ a
    · exact Multiset.dvd_lcm (Multiset.mem_filter.mpr ⟨ha, h⟩)
    · have ha' := positive a ha
      have : a = 1 := by omega
      simp [this]

theorem OMA.solution : type_of% @OMA.S_mo_192274.main := by
  intro n g
  have attainable :
      {k : ℕ | ∃ σ : Equiv.Perm (Fin n), orderOf σ = k} =
        {k : ℕ | ∃ p : n.Partition, p.parts.lcm = k} := by
    ext k
    change (∃ σ : Equiv.Perm (Fin n), orderOf σ = k) ↔
      (∃ p : n.Partition, p.parts.lcm = k)
    constructor
    · rintro ⟨σ, rfl⟩
      let p := σ.partition
      refine ⟨⟨p.parts, p.parts_pos, p.parts_sum.trans (Fintype.card_fin n)⟩, ?_⟩
      change p.parts.lcm = orderOf σ
      rw [← lcm_filter_two_le p.parts (fun _ => p.parts_pos)]
      rw [Equiv.Perm.filter_parts_partition_eq_cycleType (σ := σ), σ.lcm_cycleType]
    · rintro ⟨p, rfl⟩
      let cycles := p.parts.filter (fun a => 2 ≤ a)
      have hsum : cycles.sum ≤ Fintype.card (Fin n) := by
        rw [Fintype.card_fin, ← p.parts_sum]
        calc
          cycles.sum ≤ cycles.sum + (p.parts.filter (fun a => ¬ 2 ≤ a)).sum :=
            Nat.le_add_right _ _
          _ = p.parts.sum := by rw [← Multiset.sum_add, Multiset.filter_add_not]
      obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
        ⟨hsum, fun _ ha => (Multiset.mem_filter.mp ha).2⟩
      exact ⟨σ, by rw [← σ.lcm_cycleType, hσ, lcm_filter_two_le _ (fun _ => p.parts_pos)]⟩
  rw [attainable]
