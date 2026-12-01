import OMAStatements.S_mo_177630

open OMA.S_mo_177630

/-- Adjoining an element leaves a set unchanged exactly when it already contains that element. -/
private theorem adj_eq_self_iff {x y : HF} : adj x y = x ↔ y.val ∈ x.val := by
  constructor
  · intro h
    have hval : insert y.val x.val = x.val := congrArg Subtype.val h
    rw [← hval]
    exact ZFSet.mem_insert _ _
  · intro hy
    apply Subtype.ext
    apply ZFSet.ext
    intro w
    change w ∈ insert y.val x.val ↔ w ∈ x.val
    rw [ZFSet.mem_insert_iff]
    constructor
    · rintro (rfl | hw)
      · exact hy
      · exact hw
    · exact Or.inr

theorem OMA.solution : type_of% @OMA.S_mo_177630.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact adj_eq_self_iff.mpr (ZFSet.mem_insert y.val x.val)
  · intro x y z
    apply Subtype.ext
    apply ZFSet.ext
    intro w
    change w ∈ insert z.val (insert y.val x.val) ↔ w ∈ insert y.val (insert z.val x.val)
    simp only [ZFSet.mem_insert_iff, or_left_comm]
  · intro x y z h
    have hz : z.val ∈ insert y.val x.val := adj_eq_self_iff.mp h
    rcases ZFSet.mem_insert_iff.mp hz with heq | hmem
    · exact Or.inr (Subtype.ext heq)
    · exact Or.inl (adj_eq_self_iff.mpr hmem)
  · intro x h
    have hval : insert x.val (∅ : ZFSet) = x.val := congrArg Subtype.val h
    have hx := ZFSet.mem_insert x.val (∅ : ZFSet)
    rw [hval] at hx
    exact ZFSet.mem_irrefl x.val hx
