import OMAStatements.S_mo_430232

open OMA.S_mo_430232

private theorem evalWord_append {α G : Type*} [Group G] (letter : α → G) (u v : List α) :
    evalWord letter (u ++ v) = evalWord letter u * evalWord letter v := by
  simp only [evalWord, List.map_append, List.prod_append]

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  intro α G _ _ letter surjective
  constructor
  · rintro ⟨σ, _, M, hM⟩
    have accepts (w : List α) : M.eval w ∈ M.accept ↔ evalWord letter w = 1 := by
      rw [← DFA.mem_accepts, hM]
      rfl
    let representative (g : G) := (surjective g).choose
    have eval_representative (g : G) : evalWord letter (representative g) = g :=
      (surjective g).choose_spec
    apply Finite.of_injective (fun g => M.eval (representative g))
    intro g h same_state
    -- Appending a representative of the inverse sends both words to an accepting state.
    obtain ⟨suffix, eval_suffix⟩ := surjective g⁻¹
    have hg : evalWord letter (representative g ++ suffix) = 1 := by
      rw [evalWord_append, eval_representative, eval_suffix, mul_inv_cancel]
    have same_final_state :
        M.eval (representative g ++ suffix) = M.eval (representative h ++ suffix) := by
      simpa only [DFA.eval, DFA.evalFrom_of_append] using
        congrArg (fun q => M.evalFrom q suffix) same_state
    have hh := (accepts (representative h ++ suffix)).mp
      (same_final_state ▸ (accepts (representative g ++ suffix)).mpr hg)
    rw [evalWord_append, eval_representative] at hg hh
    exact mul_right_cancel (hg.trans hh.symm)
  · intro finiteG
    -- adapted from `regular_recognized` in wp-generalized-star-height-problem.lean
    let M : DFA α G := ⟨fun g a => g * letter a, 1, {1}⟩
    have evaluate (w : List α) (g : G) : M.evalFrom g w = g * evalWord letter w := by
      induction w generalizing g with
      | nil => simp [evalWord]
      | cons a w ih =>
        rw [DFA.evalFrom_cons, ih]
        change g * letter a * evalWord letter w = g * (letter a * evalWord letter w)
        exact mul_assoc _ _ _
    refine Language.isRegular_iff.mpr ⟨G, Fintype.ofFinite G, M, ?_⟩
    apply Set.ext
    intro w
    change M.evalFrom 1 w = 1 ↔ evalWord letter w = 1
    rw [evaluate, one_mul]
