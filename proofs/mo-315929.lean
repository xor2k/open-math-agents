import OMAStatements.S_mo_315929

open OMA.S_mo_315929

namespace OMA.Mo315929Proof

lemma preserves_of_deriv (f g : ℝ → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hf : ∀ x, deriv f x = a)
    (hg : ∀ z, HasDerivAt g a⁻¹ z)
    (hgf : ∀ x, g (f x) = x) : PreservesFlat f g := by
  intro X Y _ hY x
  have hYg : HasDerivAt (fun z => a * Y (g z)) (a * (deriv Y x * a⁻¹)) (f x) := by
    have hY' : HasDerivAt Y (deriv Y (g (f x))) (g (f x)) :=
      (hY.differentiable (by simp) _).hasDerivAt
    simpa only [Function.comp_def, hgf] using (hY'.comp (f x) (hg (f x))).const_mul a
  simp only [hf, hYg.deriv]
  field_simp

end OMA.Mo315929Proof

theorem OMA.solution : type_of% @OMA.S_mo_315929.main := by
  refine ⟨fun _ => 1, fun x => x, ?_, ?_, ?_⟩
  · refine ⟨fun t x => x + t, ?_, ?_, ?_, ?_, ?_⟩
    · fun_prop
    · intro x
      simp
    · intro s t x
      dsimp
      ring
    · intro t
      apply OMA.Mo315929Proof.preserves_of_deriv _ _ 1 one_ne_zero
      · intro x
        exact ((hasDerivAt_id x).add_const t).deriv
      · intro z
        simpa only [inv_one, id_eq] using (hasDerivAt_id z).add_const (-t)
      · intro x
        dsimp
        ring
    · intro x
      simpa only [id_eq, add_comm] using (hasDerivAt_id (0 : ℝ)).add_const x
  · refine ⟨fun t x => Real.exp t * x, ?_, ?_, ?_, ?_, ?_⟩
    · fun_prop
    · intro x
      simp
    · intro s t x
      simp only [Real.exp_add, mul_assoc]
    · intro t
      apply OMA.Mo315929Proof.preserves_of_deriv _ _ (Real.exp t) (Real.exp_ne_zero t)
      · intro x
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (Real.exp t)).deriv
      · intro z
        simpa only [Real.exp_neg, id_eq, mul_one] using
          (hasDerivAt_id z).const_mul (Real.exp (-t))
      · intro x
        change Real.exp (-t) * (Real.exp t * x) = x
        rw [Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero t), one_mul]
    · intro x
      simpa only [Real.exp_zero, one_mul] using (Real.hasDerivAt_exp (0 : ℝ)).mul_const x
  · intro a b h
    have ha : a = 0 := by simpa using h 0
    exact ⟨ha, by simpa [ha] using h 1⟩
