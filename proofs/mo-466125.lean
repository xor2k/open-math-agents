import OMAStatements.S_mo_466125

open OMA.S_mo_466125

namespace DeterminantCounterexample

private def detFn (x : G 2) : ℝ := x.val.det

private def signs (i : Fin 2) : ℝ := if i = 0 then -1 else 1

private def reflection : G 2 :=
  ⟨Matrix.diagonal signs, by
    rw [Matrix.mem_orthogonalGroup_iff', Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 <;> simp [signs, hi]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩

private lemma reflection_block : block 1 reflection := by
  intro i j h
  exact Matrix.diagonal_apply_ne _ (fun hij => h (by subst j; rfl))

private lemma det_reflection : detFn reflection = -1 := by
  norm_num [detFn, reflection, signs, Matrix.det_diagonal, Fin.prod_univ_two]

private lemma det_identity : detFn 1 = 1 :=
  Matrix.det_one

private lemma det_product (a x : G 2) : detFn (a * x) = detFn a * detFn x :=
  Matrix.det_mul _ _

end DeterminantCounterexample

open DeterminantCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466125.main) := by
  intro h
  let V : Submodule ℝ (G 2 → ℝ) := Submodule.span ℝ {detFn}
  have hdet : detFn ∈ V := Submodule.mem_span_singleton_self _
  have hV : V ≠ ⊥ := by
    intro hv
    have hz : detFn = 0 := by simpa [hv] using hdet
    have he := congrFun hz 1
    change detFn 1 = 0 at he
    rw [det_identity] at he
    exact one_ne_zero he
  have hstable : stable V := by
    intro f hf a
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    apply Submodule.mem_span_singleton.mpr
    refine ⟨detFn a * c, ?_⟩
    funext x
    change (detFn a * c) * detFn x = c * detFn (a * x)
    rw [det_product]
    ring
  have hirred : ∀ W ≤ V, stable W → W = ⊥ ∨ W = V := by
    intro W hWV _
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    obtain ⟨f, hf, hn⟩ := (Submodule.ne_bot_iff W).mp hW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hWV hf)
    have hc : c ≠ 0 := by
      intro hz
      apply hn
      simp [hz]
    apply le_antisymm hWV
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ hf
  have hspecial : ∀ f ∈ V, Continuous f ∧
      ∀ a, special 1 a → ∀ x, f (x * a) = f x := by
    intro f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    constructor
    · exact continuous_const.mul (continuous_subtype_val.matrix_det)
    · intro a ha x
      have hd : detFn a = 1 := ha.2
      change c * detFn (x * a) = c * detFn x
      rw [det_product, hd, mul_one]
  obtain ⟨f, hf, hn, _, hright⟩ :=
    h 2 1 (by decide) (by decide) V hV hstable hirred hspecial
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  have he := hright reflection reflection_block 1
  rw [one_mul] at he
  change c * detFn reflection = c * detFn 1 at he
  rw [det_reflection, det_identity] at he
  have hc : c = 0 := by linarith
  exact hn (by simp [hc])
