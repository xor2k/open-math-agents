import OMAStatements.S_mo_218327
open OMA.S_mo_218327
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_218327.main := by
  intro Y X _ _ f x h k hzero hone hpoint kzero compatible
  let r : C(HF f x, Fib f x) :=
    { toFun := fun p => ⟨k (1, p.1.1), (compatible 1 p.1.1).trans (hone _)⟩
      continuous_toFun := by fun_prop }
  refine ⟨r, ?_, ?_⟩
  · apply ContinuousMap.Homotopic.symm
    let H : C(I × Fib f x, Fib f x) :=
      { toFun := fun p => ⟨k (p.1, p.2.1), by
          rw [compatible, p.2.2, hpoint]⟩
        continuous_toFun := by fun_prop }
    refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro p
      apply Subtype.ext
      exact kzero p.1
    · intro p
      apply Subtype.ext
      rfl
  · apply ContinuousMap.Homotopic.symm
    let paths : C(I × HF f x, C(I, X)) :=
      (show C((I × HF f x) × I, X) from
        { toFun := fun q => h (q.1.1, q.1.2.1.2 q.2)
          continuous_toFun := by fun_prop }).curry
    have path_apply (p : I × HF f x) (s : I) :
        paths p s = h (p.1, p.2.1.2 s) := rfl
    let H : C(I × HF f x, HF f x) :=
      { toFun := fun p => ⟨(k (p.1, p.2.1.1), paths p), by
          constructor
          · rw [path_apply, p.2.2.1, compatible]
          · rw [path_apply, p.2.2.2, hpoint]⟩
        continuous_toFun := by fun_prop }
    refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · exact kzero p.1.1
      · apply ContinuousMap.ext
        intro s
        exact hzero (p.1.2 s)
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply ContinuousMap.ext
        intro s
        exact hone (p.1.2 s)
