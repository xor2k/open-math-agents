import OMAStatements.S_mo_223694

open OMA.S_mo_223694

private theorem exists_weight_ne_zero {G : Type*} {n : ℕ} (p : RawJoin G n) :
    ∃ i, p.1.1 i ≠ 0 := by
  by_contra! h
  simpa [h] using p.1.2.2

theorem OMA.solution : type_of% @OMA.S_mo_223694.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ n
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine Quotient.inductionOn x fun p => ?_
      apply Quotient.sound
      exact ⟨rfl, fun i _ => one_mul (p.2 i)⟩
    · intro a b x
      refine Quotient.inductionOn x fun p => ?_
      apply Quotient.sound
      exact ⟨rfl, fun i _ => mul_assoc a b (p.2 i)⟩
    · intro a x
      refine Quotient.inductionOn x fun p h => ?_
      obtain ⟨i, hi⟩ := exists_weight_ne_zero p
      have hr : (joinSetoid G n).r (p.1, fun j => a * p.2 j) p :=
        Quotient.exact h
      exact mul_right_cancel ((hr.2 i hi).trans (one_mul _).symm)
  · intro G _ n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      refine Quotient.inductionOn₂ x y fun p q h => ?_
      have hr := Quotient.exact (s := joinSetoid G (n + 1)) h
      apply Quotient.sound
      refine ⟨Subtype.ext (funext fun i => ?_), fun i hi => ?_⟩
      · simpa [Fin.snoc_castSucc] using congrFun (congrArg Subtype.val hr.1) i.castSucc
      · simpa [Fin.snoc_castSucc] using
          hr.2 i.castSucc (by simpa [Fin.snoc_castSucc] using hi)
    · intro a x
      refine Quotient.inductionOn x fun p => ?_
      apply Quotient.sound
      refine ⟨rfl, fun j hj => ?_⟩
      refine Fin.lastCases (fun h => ?_) (fun i _ => ?_) j hj
      · exact (h (by simp [Fin.snoc_last])).elim
      · simp [Fin.snoc_castSucc]
    · intro x
      refine Quotient.inductionOn x fun p => ?_
      apply Quotient.sound
      refine ⟨Subtype.ext (funext fun j => ?_), fun _ _ => rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    · intro x
      refine Quotient.inductionOn x fun p => ?_
      apply Quotient.sound
      refine ⟨Subtype.ext (funext fun j => ?_), fun j hj => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      · refine Fin.lastCases (fun _ => ?_) (fun i hi => ?_) j hj
        · simp [Fin.snoc_last]
        · exact (hi (by simp [Fin.snoc_castSucc])).elim
  · intro G _ H n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      refine Quotient.inductionOn₂ x y fun p q h => ?_
      have hr : (joinSetoid G n).r (p.1, fun i => (p.2 i).val)
          (q.1, fun i => (q.2 i).val) := Quotient.exact h
      exact Quotient.sound ⟨hr.1, fun i hi => Subtype.ext (hr.2 i hi)⟩
    · intro h x
      refine Quotient.inductionOn x fun p => ?_
      apply Quotient.sound
      exact ⟨rfl, fun _ _ => rfl⟩
    · intro x
      refine Quotient.inductionOn x fun p => ?_
      apply Quotient.sound
      refine ⟨rfl, fun j _ => ?_⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    · intro a x y
      refine Quotient.inductionOn₂ x y fun p q h => ?_
      have hr : (joinSetoid G n).r (p.1, fun i => a * (p.2 i).val)
          (q.1, fun i => (q.2 i).val) := Quotient.exact h
      obtain ⟨i, hi⟩ := exists_weight_ne_zero p
      have ha : a = (q.2 i).val * (p.2 i).val⁻¹ :=
        (eq_mul_inv_iff_mul_eq).mpr (hr.2 i hi)
      rw [ha]
      exact H.mul_mem (q.2 i).property (H.inv_mem (p.2 i).property)
  · intro G _ _ n i
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact Quotient.inductionOn x fun p => p.1.2.1 i
    · intro x
      exact Quotient.inductionOn x fun p => p.1.2.2
    · exact continuous_quot_lift (fun _ _ h => congrFun (congrArg Subtype.val h.1) i)
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
