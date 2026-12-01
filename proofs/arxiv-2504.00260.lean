import OMAStatements.S_arxiv_2504_00260

open OMA.S_arxiv_2504_00260

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d independent T A
  let B := T.toAddMonoidHom.comp A
  have hB : Function.Injective B := T.injective.comp independent
  refine ⟨{ le := Precedes B
            lt := fun x y => Precedes B x y ∧ ¬ Precedes B y x
            le_refl := ?_
            le_trans := ?_
            le_antisymm := ?_ }, ?_⟩
  · intro x
    exact ⟨0, fun i => le_rfl, by simp⟩
  · rintro x y z ⟨c, hc, hxy⟩ ⟨e, he, hyz⟩
    refine ⟨c + e, fun i => ?_, ?_⟩
    · rw [Finsupp.add_apply]
      exact add_nonpos (hc i) (he i)
    · rw [map_add, ← hxy, ← hyz]
      abel
  · rintro x y ⟨c, hc, hxy⟩ ⟨e, he, hyx⟩
    have hsum : c + e = 0 := hB (by
      rw [map_add, map_zero, ← hxy, ← hyx]
      abel)
    have hc_zero : c = 0 := by
      ext i
      have hi := congrArg (fun f : Monomial I => f i) hsum
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at hi
      have hci := hc i
      have hei := he i
      change c i = 0
      omega
    have hyx_zero : y - x = 0 := by simpa [hc_zero] using hxy
    exact (sub_eq_zero.mp hyx_zero).symm
  · intro x y
    refine ⟨Iff.rfl, ?_⟩
    constructor
    · rintro ⟨c, hc, h⟩
      change y - x = T (A c) at h
      exact ⟨c, hc, by
        simpa only [map_sub, AddEquiv.symm_apply_apply] using congrArg T.symm h⟩
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, ?_⟩
      change y - x = T (A c)
      simpa only [map_sub, AddEquiv.apply_symm_apply] using congrArg T h
