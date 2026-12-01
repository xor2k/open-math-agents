import OMAStatements.S_mo_282245

theorem OMA.solution : type_of% @OMA.S_mo_282245.main := by
  intro g Λ b _r _full E _R _extends _alt _invariant _positive d pos _div leftBlock rightBlock
  constructor
  · intro h i
    -- A preimage of the dual basis vector exhibits 1 as a multiple of d i.
    obtain ⟨x, hx⟩ := h.2 (b.coord (Sum.inr i))
    have hmul : d i * b.equivFun x (Sum.inl i) = 1 := by
      rw [← rightBlock x i, hx, b.coord_apply, b.repr_self, Finsupp.single_eq_same]
    have hdvd : d i ∣ (1 : ℤ) := ⟨_, hmul.symm⟩
    have hle := Int.le_of_dvd Int.zero_lt_one hdvd
    exact le_antisymm hle (pos i)
  · intro hd
    constructor
    · intro x y hxy
      apply b.equivFun.injective
      funext j
      cases j with
      | inl i =>
        have h := DFunLike.congr_fun hxy (b (Sum.inr i))
        simpa only [rightBlock, hd, one_mul] using h
      | inr i =>
        have h := DFunLike.congr_fun hxy (b (Sum.inl i))
        apply neg_injective
        simpa only [leftBlock, hd, one_mul] using h
    · intro f
      -- Swapping the two blocks and negating the second gives the inverse coordinates.
      let c : Fin g ⊕ Fin g → ℤ :=
        Sum.elim (fun i => f (b (Sum.inr i))) (fun i => -f (b (Sum.inl i)))
      let x := b.equivFun.symm c
      have hcoord : b.equivFun x = c := b.equivFun.apply_symm_apply c
      refine ⟨x, b.ext ?_⟩
      intro j
      cases j with
      | inl i => simp [leftBlock, hd, hcoord, c]
      | inr i => simp [rightBlock, hd, hcoord, c]
