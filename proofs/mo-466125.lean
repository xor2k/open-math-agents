import OMAStatements.S_mo_466125

open OMA.S_mo_466125

private noncomputable def reflection : G 2 :=
  ⟨Matrix.diagonal ![-1, 1], (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).2 (by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num)⟩

private theorem reflection_block : block 1 reflection := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ (fun h => hij (h ▸ Iff.rfl))

private theorem reflection_det : reflection.val.det = -1 := by
  change (Matrix.diagonal (![-1, 1] : Fin 2 → ℝ)).det = -1
  norm_num [Fin.prod_univ_two]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466125.main) := by
  intro h
  let χ : G 2 → ℝ := fun x => x.val.det
  let V : Submodule ℝ (G 2 → ℝ) := Submodule.span ℝ {χ}
  have detMul (a b : G 2) : χ (a * b) = χ a * χ b := Matrix.det_mul _ _
  have detOne : χ 1 = 1 := Matrix.det_one
  have hχ : χ ≠ 0 := by
    intro hz
    have hz' : χ 1 = 0 := congrFun hz 1
    exact one_ne_zero (detOne.symm.trans hz')
  have atomV : IsAtom V := nonzero_span_atom χ hχ
  have stableV : stable V := by
    intro f hf a
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    refine Submodule.mem_span_singleton.mpr ⟨c * χ a, ?_⟩
    funext x
    change (c * χ a) * χ x = c * χ (a * x)
    rw [detMul, mul_assoc]
  have continuousχ : Continuous χ := continuous_subtype_val.matrix_det
  have invariantV (f : G 2 → ℝ) (hf : f ∈ V) :
      Continuous f ∧ ∀ a, special 1 a → ∀ x, f (x * a) = f x := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    refine ⟨continuous_const.mul continuousχ, ?_⟩
    intro a ha x
    change c * χ (x * a) = c * χ x
    rw [detMul, show χ a = 1 from ha.2, mul_one]
  obtain ⟨f, hf, hfnz, _, hblock⟩ :=
    h 2 1 (by decide) (by decide) V atomV.1 stableV
      (fun _ hW _ => atomV.le_iff.mp hW) invariantV
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  have heq := hblock reflection reflection_block 1
  change c * χ (1 * reflection) = c * χ 1 at heq
  rw [one_mul, detOne, show χ reflection = -1 from reflection_det] at heq
  have hc : c = 0 := by linarith
  exact hfnz (by simp [hc])
