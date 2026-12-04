import OMAStatements.S_mo_444289

open OMA.S_mo_444289

theorem OMA.solution : type_of% @OMA.S_mo_444289.main := by
  constructor
  · constructor
    · intro n j hne v hv _
      have hsum (w : List Bool) : (w.map (fun _ => (1 : ℕ))).sum = w.length := by
        induction w with
        | nil => rfl
        | cons x w ih =>
          simpa only [List.map_cons, List.sum_cons, List.length_cons, ih] using
            Nat.add_comm 1 w.length
      have hvzero : v = 0 := by
        apply Finsupp.ext
        intro w
        change v w = 0
        by_contra hw
        obtain ⟨hlen, hdeg⟩ := hv w (Finsupp.mem_support_iff.mpr hw)
        exact hne (hlen.symm.trans ((hsum w).symm.trans hdeg))
      refine ⟨0, ?_, ?_⟩
      · simp [pureDeg]
      · simpa [bd] using hvzero.symm
    · intro h
      have hpure : pureDeg degree 2 3 (Finsupp.single [true, false] (1 : ℚ)) := by
        intro w hw
        have hword : w = [true, false] :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
        subst w
        exact ⟨rfl, rfl⟩
      have hcycle : bd cubic (Finsupp.single [true, false] (1 : ℚ)) = 0 := by
        simp [bd, bdWord, cubic, push]
      obtain ⟨u, hu, hb⟩ := h 2 3 (by decide) _ hpure hcycle
      have hs : u.support ⊆ {([false, false, false] : List Bool)} := by
        intro w hw
        obtain ⟨hlen, hdeg⟩ := hu w hw
        apply Finset.mem_singleton.mpr
        obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
        cases a <;> cases b <;> cases c <;> norm_num [degree] at hdeg <;> rfl
      obtain ⟨c, rfl⟩ := Finsupp.support_subset_singleton'.mp hs
      have hboundary :
          bd cubic (Finsupp.single [false, false, false] c) =
            c • (Finsupp.single [true, false] (1 : ℚ) - Finsupp.single [false, true] 1) := by
        simp [bd, bdWord, cubic, push]
      rw [hboundary] at hb
      have hleft : c = 1 := by
        simpa [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, smul_eq_mul] using
          congrArg (fun v : Chains Bool => v [true, false]) hb
      have hright : c = 0 := by
        simpa [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, smul_eq_mul] using
          congrArg (fun v : Chains Bool => v [false, true]) hb
      exact zero_ne_one (hright.symm.trans hleft)
  · intro B m d hd h
    have heq : gr m d = m := by
      funext x y
      cases hxy : m x y with
      | none => simp [gr, hxy]
      | some z => simp [gr, hxy, hd x y z hxy]
    simpa only [heq] using h
