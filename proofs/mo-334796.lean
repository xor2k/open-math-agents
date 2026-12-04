import OMAStatements.S_mo_334796

open OMA.S_mo_334796

theorem OMA.solution : type_of% @OMA.S_mo_334796.main := by
  intro F instF n instN c hc i s k t hk ht
  have hstep (m : ℕ) : c s ≤ c (s + (m : ZMod n)) + m := by
    induction m with
    | zero => simp
    | succ m ih =>
        have h := (hc (s + (m : ZMod n))).2
        rw [Nat.cast_succ, ← add_assoc s (m : ZMod n) 1]
        omega
  unfold viaProj
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨j, a, b, l, hl, rfl⟩
    have hb := hstep b.val
    rw [b.property.1] at hb
    have ha := a.property.2.2
    have hbound : c s ≤ l.val + k := by omega
    exact Submodule.subset_span ⟨⟨l, hbound⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨l, rfl⟩
    let a : PathIx i s k (c s) :=
      ⟨l.val.val, l.val.property.1, lt_of_lt_of_le l.val.property.2.1 ht.2, l.property⟩
    let b : PathIx s s (c s) t :=
      ⟨0, by simp, by exact ht.1, by simpa using ht.2⟩
    exact Submodule.subset_span ⟨s, a, b, l.val, by simp [a, b], rfl⟩
