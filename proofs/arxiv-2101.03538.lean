import OMAStatements.S_arxiv_2101_03538

open OMA.S_arxiv_2101_03538

noncomputable section

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def swapMatrix : Mat := !![0, 1; 1, 0]

private def firstProjection : Mat := !![1, 0; 0, 0]

private def secondProjection : Mat := !![0, 0; 0, 1]

private theorem swap_sq : swapMatrix * swapMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem projections_mul : firstProjection * secondProjection = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstProjection, secondProjection, Matrix.mul_apply, Fin.sum_univ_two]

private def evaluateGenerator : Generator 2 → Mat
  | .loop _ => swapMatrix
  | .crossing (.braid _ _) => -1
  | .crossing (.singular _) => firstProjection

private def evaluateFree : Free 2 →ₐ[ℂ] Mat := FreeAlgebra.lift ℂ evaluateGenerator

/-- The sign character of the ordinary braid generator satisfies the quadratic relation
at every parameter. The involution representing the loop then makes the mixed loop
relation automatic. -/
private theorem evaluate_rel (q : ℂˣ) {x y : Free 2} (h : Relations q 2 x y) :
    evaluateFree x = evaluateFree y := by
  cases h <;>
    simp [evaluateFree, t, g, p, FreeAlgebra.lift_ι_apply, evaluateGenerator, swap_sq, map_sub,
      mul_assoc]
  case tPFar i hi =>
    have := i.isLt
    omega
  case tMixed => rw [← mul_assoc, swap_sq, one_mul]

private def evaluate (q : ℂˣ) : Hecke q 2 →ₐ[ℂ] Mat :=
  RingQuot.liftAlgHom ℂ ⟨evaluateFree, fun _ _ h => evaluate_rel q h⟩

private theorem word_append (q : ℂˣ) (u v : List (Generator 2)) :
    word q (u ++ v) = word q u * word q v := by
  simp [word]

private theorem evaluate_singleton (q : ℂˣ) (x : Generator 2) :
    evaluate q (word q [x]) = evaluateGenerator x := by
  simp [word, evaluate, evaluateFree, FreeAlgebra.lift_ι_apply]

private theorem crossing_word_kills (q : ℂˣ) (w : List (Crossing 2))
    (h : 0 < (w.map crossingDegree).sum) :
    evaluate q (word q (w.map Generator.crossing)) * secondProjection = 0 := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w x ih =>
    rw [List.map_append, word_append, map_mul, List.map_singleton, evaluate_singleton]
    cases x with
    | braid i b =>
      have hw : 0 < (w.map crossingDegree).sum := by simpa [crossingDegree] using h
      simp [evaluateGenerator, ih hw]
    | singular i => simp [evaluateGenerator, mul_assoc, projections_mul]

private def columnKernel (q : ℂˣ) : Submodule ℂ (Hecke q 2) :=
  LinearMap.ker ((LinearMap.mulRight ℂ secondProjection).comp (evaluate q).toLinearMap)

private theorem mem_columnKernel (q : ℂˣ) (a : Hecke q 2) :
    a ∈ columnKernel q ↔ evaluate q a * secondProjection = 0 := by
  simp [columnKernel]

private theorem typeA_le_columnKernel (q : ℂˣ) :
    typeA q 2 1 ≤ columnKernel q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact (mem_columnKernel q _).mpr (crossing_word_kills q w (by omega))

/-- A word ending in a positive-degree type A factor annihilates the second coordinate. -/
private theorem candidates_le_columnKernel (q : ℂˣ) (prime : Bool) :
    Submodule.span ℂ (candidates q 2 1 prime) ≤ columnKernel q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_, a, _, ha, rfl⟩
  have ha' := (mem_columnKernel q a).mp (typeA_le_columnKernel q ha)
  apply (mem_columnKernel q _).mpr
  rw [map_mul, mul_assoc, ha', mul_zero]

private def witnessWord : List (Generator 2) := [.crossing (.singular 0)] ++ [.loop false]

private theorem witness_mem (q : ℂˣ) : word q witnessWord ∈ component q 2 1 := by
  apply Submodule.subset_span
  exact ⟨witnessWord, rfl, rfl⟩

private theorem witness_entry (q : ℂˣ) :
    (evaluate q (word q witnessWord) * secondProjection) 0 1 = 1 := by
  rw [witnessWord, word_append, map_mul, evaluate_singleton, evaluate_singleton]
  change (firstProjection * swapMatrix * secondProjection) 0 1 = 1
  simp [firstProjection, swapMatrix, secondProjection, Matrix.mul_apply, Fin.sum_univ_two]

private theorem span_ne_component (q : ℂˣ) (prime : Bool) :
    Submodule.span ℂ (candidates q 2 1 prime) ≠ component q 2 1 := by
  intro hspan
  have hw := witness_mem q
  rw [← hspan] at hw
  have hk := (mem_columnKernel q (word q witnessWord)).mp (candidates_le_columnKernel q prime hw)
  have hentry := congrArg (fun m : Mat => m 0 1) hk
  change (evaluate q (word q witnessWord) * secondProjection) 0 1 = 0 at hentry
  rw [witness_entry] at hentry
  exact one_ne_zero hentry

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_03538.main) := by
  intro h
  exact span_ne_component 1 false (h 1 2 1 (by decide) false)
