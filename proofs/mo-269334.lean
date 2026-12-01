import OMAStatements.S_mo_269334

open Finset OMA.S_mo_269334

private theorem mem_induced_iff {m n N : ℕ} (left : Fin m → Finset (Fin N))
    (right : Fin n → Finset (Fin N)) (e : Fin m × Fin n) :
    e ∈ induced left right ↔ ∃ i, i ∈ left e.1 ∧ i ∈ right e.2 := by
  simp only [induced, mem_filter, mem_univ, true_and, Finset.Nonempty, mem_inter]

private theorem mem_biclique_union_iff {m n N : ℕ} (A : Fin N → Finset (Fin m))
    (B : Fin N → Finset (Fin n)) (e : Fin m × Fin n) :
    e ∈ (univ.biUnion fun i => A i ×ˢ B i) ↔ ∃ i, e.1 ∈ A i ∧ e.2 ∈ B i := by
  simp only [mem_biUnion, mem_univ, true_and, mem_product]

theorem OMA.solution : type_of% @OMA.S_mo_269334.main := by
  intro m n N E k
  have nat_le (a b : ℕ) : (a : WithTop ℕ) ≤ (b : WithTop ℕ) ↔ a ≤ b :=
    WithTop.coe_le_coe
  -- The infimum is at most a finite bound exactly when some feasible labeling meets that bound.
  -- adapted from `cost_iff` in proofs/mo-359597.lean
  rw [minimumAdded, Finset.inf_le_iff (WithTop.natCast_lt_top (α := ℕ) k)]
  simp only [mem_filter, mem_univ, true_and, nat_le]
  constructor
  · rintro ⟨⟨left, right⟩, hE, hk⟩
    refine ⟨induced left right, fun i => univ.filter (fun a => i ∈ left a),
      fun i => univ.filter (fun b => i ∈ right b), hE, hk, ?_⟩
    ext e
    simp only [mem_induced_iff, mem_biclique_union_iff, mem_filter, mem_univ, true_and]
  · rintro ⟨F, A, B, hE, hk, rfl⟩
    let left : Fin m → Finset (Fin N) := fun a => univ.filter (fun i => a ∈ A i)
    let right : Fin n → Finset (Fin N) := fun b => univ.filter (fun i => b ∈ B i)
    have hInduced : induced left right = univ.biUnion (fun i => A i ×ˢ B i) := by
      ext e
      simp only [mem_induced_iff, mem_biclique_union_iff, left, right,
        mem_filter, mem_univ, true_and]
    exact ⟨(left, right), by simpa only [hInduced] using hE, by simpa only [hInduced] using hk⟩
