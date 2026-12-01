import OMAStatements.S_mo_318863

open Finset OMA.S_mo_318863

/-- When all members of the antichain are nonempty, compare each weight with the
corresponding summand of the Ahlswede–Zhang identity. At a facet or free face,
the intersection of antichain members contained in the omitted set is the unique such member. -/
theorem OMA.solution : type_of% @OMA.S_mo_318863.main := by
  classical
  intro n A hA
  obtain rfl | hAne := A.eq_empty_or_nonempty
  · simp [weight, Free]
  by_cases hempty : (∅ : Finset (Fin n)) ∈ A
  · -- The empty member carries all the weight, since each free face has a singleton omitted set.
    have hAall : ∀ s ∈ A, s = ∅ := fun s hs => (hA.eq hempty hs (empty_subset s)).symm
    rw [Finset.sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp [weight, hempty]
    · intro s _ hs
      have hnot : s ∉ A := fun h => hs (hAall s h)
      by_cases hfree : Free A s
      · rw [weight, if_neg hnot, if_pos hfree]
        obtain ⟨_, t, ht, _, hcard, _⟩ := hfree
        rw [hAall t ht, card_empty, zero_add] at hcard
        simp [← hcard]
      · simp [weight, hnot, hfree]
  have : Nonempty (Fin n) := by
    obtain ⟨t, ht⟩ := hAne
    obtain ⟨i, _⟩ := nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem ht hempty)
    exact ⟨i⟩
  rw [← AhlswedeZhang.infSum_eq_one hAne hempty]
  unfold AhlswedeZhang.infSum
  simp only [Fintype.card_fin]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ A
  · have hsne : s.Nonempty := nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hs hempty)
    rw [weight, if_pos hs, truncatedInf_of_isAntichain hA hs, div_mul_cancel_left₀]
    exact Nat.cast_ne_zero.mpr hsne.card_pos.ne'
  · rw [weight, if_neg hs]
    by_cases hfree : Free A s
    · rw [if_pos hfree]
      obtain ⟨_, t, ht, hts, hcard, huniq⟩ := hfree
      have hs' : s ∈ upperClosure (A : Set (Finset (Fin n))) := ⟨t, ht, hts⟩
      have hinf : A.truncatedInf s = t := by
        rw [truncatedInf_of_mem hs']
        refine inf'_eq_of_forall _ _ ?_
        intro u hu
        obtain ⟨huA, hus⟩ := mem_filter.mp hu
        exact huniq u huA hus
      rw [hinf, ← hcard, Nat.add_sub_cancel]
    · rw [if_neg hfree]
      positivity
