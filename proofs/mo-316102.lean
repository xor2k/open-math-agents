import OMAStatements.S_mo_316102

theorem OMA.solution : type_of% @OMA.S_mo_316102.main := by
  constructor
  · intro V _ _ P w hneg hw
    -- Choose the positive representative of each signed root.
    let pos (a : V) : V := if a ∈ P then a else -a
    have pos_mem {a : V} (ha : a ∈ P ∨ -a ∈ P) : pos a ∈ P := by
      by_cases h : a ∈ P
      · simpa only [pos, if_pos h] using h
      · simpa only [pos, if_neg h] using ha.resolve_left h
    have pos_inverse (u : V ≃+ V) {a : V} (ha : a ∈ P) :
        pos (u.symm (pos (u a))) = a := by
      by_cases h : u a ∈ P
      · simp only [pos, if_pos h, AddEquiv.symm_apply_apply, if_pos ha]
      · simp only [pos, if_neg h, map_neg, AddEquiv.symm_apply_apply,
          if_neg (hneg a ha), neg_neg]
    have map_pos (b : V) :
        w (pos (w.symm b)) = if w.symm b ∈ P then b else -b := by
      by_cases h : w.symm b ∈ P <;>
        simp only [pos, h, if_true, if_false, map_neg, AddEquiv.apply_symm_apply]
    have hsum :
        (∑ a ∈ P, w a) =
          ∑ b ∈ P, (if w.symm b ∈ P then b else -b) := by
      refine Finset.sum_nbij' (fun a => pos (w a)) (fun b => pos (w.symm b))
        ?_ ?_ ?_ ?_ ?_
      · exact fun a ha => pos_mem ((hw a).2 (Or.inl ha))
      · intro b hb
        apply pos_mem
        exact (hw (w.symm b)).1 (Or.inl (by simpa only [AddEquiv.apply_symm_apply]))
      · exact fun a ha => pos_inverse w ha
      · exact fun b hb => pos_inverse w.symm hb
      · intro a ha
        rw [← map_pos, pos_inverse w ha]
    rw [map_sum, hsum]
    calc
      (∑ b ∈ P, (if w.symm b ∈ P then b else -b)) =
          ∑ b ∈ P, (b - if w.symm b ∉ P then 2 • b else 0) := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : w.symm b ∈ P
        · simp [hb]
        · simp [hb, two_nsmul]
      _ = (∑ b ∈ P, b) - 2 • (∑ b ∈ P.filter (fun b => w.symm b ∉ P), b) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.smul_sum]
  · refine ⟨1, by simp, by decide, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_singleton] at hx ⊢
      rw [hx]
    · simpa only [Finset.sum_singleton] using (by decide : -(1 : ℤ) ≠ 1)
