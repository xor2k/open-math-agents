import OMAStatements.S_mo_133437

theorem OMA.solution : type_of% @OMA.S_mo_133437.main := by
  intro ω ω' _ h'
  let U := ω.bind fun k => Ultrafilter.map (Prod.mk k) ω'
  refine ⟨U, fun A => Iff.rfl, ?_⟩
  intro F hF
  induction F, hF using Set.Finite.induction_on with
  | empty => exact Ultrafilter.empty_notMem
  | @insert p S _ _ ih =>
    rw [Set.insert_eq, Ultrafilter.union_mem_iff]
    rintro (hp | hs)
    · change {k : ℕ | {n : ℕ | (k, n) ∈ ({p} : Set (ℕ × ℕ))} ∈ ω'} ∈ ω at hp
      obtain ⟨k, hk⟩ := Ultrafilter.nonempty_of_mem hp
      apply h' p.2
      apply Ultrafilter.mem_coe.mp
      exact Filter.mem_of_superset (Ultrafilter.mem_coe.mpr hk)
        (fun _ he => congrArg Prod.snd (Set.mem_singleton_iff.mp he))
    · exact ih hs
