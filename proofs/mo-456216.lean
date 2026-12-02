import OMAStatements.S_mo_456216

open OMA.S_mo_456216

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have diagonal (u : X → X) : iterateDist u u = 0 := by
    refine le_antisymm (iSup_le fun x => iSup_le fun n => ?_) bot_le
    simp
  -- adapted from `hbound` in proofs/mo-186924.lean
  have point_le (u v : X → X) (x : X) (n : ℕ) :
      edist ((u^[n]) x) ((v^[n]) x) ≤ iterateDist u v :=
    le_iSup₂ (f := fun y k => edist ((u^[k]) y) ((v^[k]) y)) x n
  refine ⟨diagonal f, ?_, ?_, ?_⟩
  · unfold iterateDist
    exact iSup_congr fun x => iSup_congr fun n => edist_comm ((f^[n]) x) ((g^[n]) x)
  · refine iSup_le fun x => iSup_le fun n => ?_
    exact (edist_triangle ((f^[n]) x) ((g^[n]) x) ((h^[n]) x)).trans
      (add_le_add (point_le f g x n) (point_le g h x n))
  · constructor
    · intro hzero
      funext x
      apply edist_eq_zero.mp
      have hle := point_le f g x 1
      simpa [Function.iterate_one, hzero] using hle
    · rintro rfl
      exact diagonal f
