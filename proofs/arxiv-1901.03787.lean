import OMAStatements.S_arxiv_1901_03787

open OMA.S_arxiv_1901_03787

private theorem above_iff {u v : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)} :
    Above u v ↔ ∀ i, v.1 i ≤ u.1 i ∧ u.1 i + u.2 i = v.1 i + v.2 i := by
  constructor
  · rintro ⟨moved, hmove, hleft, hright⟩ i
    rw [hleft, hright, Finsupp.tsub_apply, Finsupp.add_apply]
    have hi := hmove i
    omega
  · intro h
    refine ⟨u.1 - v.1, ?_, ?_, ?_⟩
    · intro i
      rw [Finsupp.tsub_apply]
      exact Nat.sub_le _ _
    · apply Finsupp.ext
      intro i
      simp only [Finsupp.tsub_apply]
      have hleft := (h i).1
      omega
    · apply Finsupp.ext
      intro i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      obtain ⟨hleft, htotal⟩ := h i
      omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03787.main := by
  intro p w hw c top
  have hc (i : ℕ) : c i = min (p - 1) (w.1 i + w.2 i) := by
    simp only [c, Finsupp.mapRange_apply, Finsupp.add_apply]
  have hleft (i : ℕ) : w.1 i ≤ c i := by
    rw [hc]
    exact le_min (hw i) (Nat.le_add_right _ _)
  have htotal (i : ℕ) : top.1 i + top.2 i = w.1 i + w.2 i := by
    change c i + (w.2 - (c - w.1)) i = _
    simp only [Finsupp.tsub_apply]
    have hlower := hleft i
    have hupper : c i ≤ w.1 i + w.2 i := by
      rw [hc]
      exact min_le_right _ _
    omega
  refine ⟨?_, above_iff.mpr (fun i => ⟨hleft i, htotal i⟩), ?_⟩
  · intro i
    change c i ≤ p - 1
    rw [hc]
    exact min_le_left _ _
  · intro x hx hxw
    apply above_iff.mpr
    intro i
    have hxtotal := ((above_iff.mp hxw) i).2
    refine ⟨?_, (htotal i).trans hxtotal.symm⟩
    change x.1 i ≤ c i
    rw [hc]
    exact le_min (hx i) (by omega)
