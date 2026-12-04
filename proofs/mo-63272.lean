import OMAStatements.S_mo_63272

open OMA.S_mo_63272

theorem OMA.solution : type_of% @OMA.S_mo_63272.main := by
  intro C T H _ _ _ _ _ A dF wedgeF hA hchange
  have hbase (a : C) : dF (a +ᵥ A) = wedgeF a := by
    rw [hchange, hA, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext B
    change dF B = 0 ↔ B ∈ (fun a : C => a +ᵥ A) '' (wedgeF.ker : Set C)
    constructor
    · intro hB
      refine ⟨B -ᵥ A, LinearMap.mem_ker.mpr ?_, vsub_vadd B A⟩
      rw [← hbase, vsub_vadd, hB]
    · rintro ⟨a, ha, rfl⟩
      exact (hbase a).trans (LinearMap.mem_ker.mp ha)
  · intro hw
    ext B
    change dF B = 0 ↔ B ∈ Set.univ
    constructor
    · intro _
      exact Set.mem_univ B
    · intro _
      rw [← vsub_vadd B A, hbase, hw, LinearMap.zero_apply]
  · intro a ha hne
    constructor
    · intro s t hst
      have hsmul : s • a = t • a := by
        simpa only [vadd_vsub] using congrArg (fun B : T => B -ᵥ A) hst
      have hz : (s - t) • a = 0 := by
        rw [sub_smul, hsmul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne)
    · intro t
      rw [hbase, map_smul, LinearMap.mem_ker.mp ha, smul_zero]
  · intro L V _ a x y z
    simp [cyc]
