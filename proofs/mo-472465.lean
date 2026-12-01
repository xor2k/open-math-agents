import OMAStatements.S_mo_472465

open OMA.S_mo_472465

/-- The intersection table records precisely the capacity available to each pair of indices. -/
theorem OMA.solution : type_of% @OMA.S_mo_472465.main := by
  intro I S _ _ _ _ A B m k hA hB
  let D := (c : Fin m) × Fin (k c)
  let intersection (p : I × I) := A p.1 ∩ B p.2
  constructor
  · rintro ⟨x, hx⟩
    choose i j hi hj using hx
    let cell (v : D) := (i v.1 v.2, j v.1 v.2)
    refine ⟨cell, fun c => (hi c).1, fun c => (hj c).1, ?_⟩
    intro p
    change Fintype.card {v : D // cell v = p} ≤ (intersection p).card
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun v => (⟨x v.val, ?_⟩ : ↥(intersection p))) ?_
    · have hv : x v.val ∈ intersection (cell v.val) :=
        Finset.mem_inter.mpr ⟨(hi v.val.1).2 v.val.2, (hj v.val.1).2 v.val.2⟩
      exact Eq.mp (congrArg (fun q => x v.val ∈ intersection q) v.property) hv
    · intro v w hvw
      exact Subtype.ext (x.injective (congrArg Subtype.val hvw))
  · rintro ⟨cell, hi, hj, hcapacity⟩
    have available (p : I × I) : Nonempty ({v : D // cell v = p} ↪ ↥(intersection p)) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_coe]
      exact hcapacity p
    let pick (p : I × I) := Classical.choice (available p)
    -- An element in an intersection uniquely determines its row and column.
    let forget : (Σ p : I × I, ↥(intersection p)) ↪ S :=
      ⟨fun v => v.2.val, by
        rintro ⟨p, a⟩ ⟨q, b⟩ hab
        change a.val = b.val at hab
        have ha := Finset.mem_inter.mp a.property
        have hb := Finset.mem_inter.mp b.property
        rw [← hab] at hb
        have hpq : p = q := Prod.ext
          (by by_contra h; exact Finset.disjoint_left.mp (hA h) ha.1 hb.1)
          (by by_contra h; exact Finset.disjoint_left.mp (hB h) ha.2 hb.2)
        subst q
        exact congrArg (Sigma.mk p) (Subtype.ext hab)⟩
    -- adapted from `exists_rounds_of_bins` in BurningNumberConjecture.burning_number_conjecture.variants.norin_turcotte.lean
    let x : D ↪ S := (Equiv.sigmaFiberEquiv cell).symm.toEmbedding.trans
      ((Function.Embedding.sigmaMap (Function.Embedding.refl (I × I)) pick).trans forget)
    have hx (v : D) : x v ∈ intersection (cell v) := (pick (cell v) ⟨v, rfl⟩).property
    exact ⟨x, fun c => ⟨fun d => (cell ⟨c, d⟩).1, fun d => (cell ⟨c, d⟩).2,
      ⟨hi c, fun d => (Finset.mem_inter.mp (hx ⟨c, d⟩)).1⟩,
      ⟨hj c, fun d => (Finset.mem_inter.mp (hx ⟨c, d⟩)).2⟩⟩⟩
