import OMAStatements.S_mo_220736

open OMA.S_mo_220736

theorem OMA.solution : type_of% @OMA.S_mo_220736.main := by
  intro v e t s d n m
  simp only [generate, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have multiplicity_le (r : Trace e t) : m r ≤ bound n := by
    by_cases hz : m r = 0
    · rw [hz]
      exact Nat.zero_le _
    · obtain ⟨i, hi⟩ := (h.1 r hz).1
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
      -- The edge-time incidence sum contains the multiplicity of every trace occupying that pair.
      calc
        m r ≤ ∑ q : Trace e t, if q i = some a then m q else 0 := by
          simpa only [ha, if_true] using
            (Finset.single_le_sum (f := fun q : Trace e t => if q i = some a then m q else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
        _ = n i a := h.2 i a
        _ ≤ ∑ b, n i b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        _ ≤ bound n := by
          unfold bound
          exact Finset.single_le_sum (f := fun j : Fin t => ∑ b, n j b)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let f (r : Trace e t) : Fin (bound n + 1) := ⟨m r, Nat.lt_succ_of_le (multiplicity_le r)⟩
  exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩
