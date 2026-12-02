import OMAStatements.S_mo_406751

-- adapted from `image_stable` in proofs/Green87.green_87.variants.order.R1.H2.lean
private theorem image_stable {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (S : Finset α) :
    S.image π = S ↔ ∀ x, π x ∈ S ↔ x ∈ S := by
  refine Finset.ext_iff.trans (π.surjective.forall.trans ?_)
  refine forall_congr' fun x => ?_
  rw [π.injective.mem_finset_image]
  exact iff_comm

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  rw [Multiset.map_id', Multiset.ext, image_stable]
  refine π.surjective.forall.trans (forall_congr' fun x => ?_)
  -- Each letter has multiplicity zero or one.
  rw [Multiset.count_map_eq_count' _ _ π.injective]
  simp only [Multiset.count_eq_of_nodup S.nodup, Finset.mem_val]
  by_cases hx : x ∈ S <;> by_cases hy : π x ∈ S <;> simp [hx, hy]
