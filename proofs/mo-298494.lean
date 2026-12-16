import OMAStatements.S_mo_298494

open OMA.S_mo_298494

theorem OMA.solution : type_of% @OMA.S_mo_298494.main := by
  intro i j hij ⟨f, hf⟩
  let z : Configuration :=
    ⟨fun k => (k.val : ℂ), by
      intro x y h
      exact Fin.ext (Nat.cast_injective h)⟩
  let w : Configuration :=
    ⟨fun k => 2 * (k.val : ℂ), by
      intro x y h
      have h' : (x.val : ℂ) = (y.val : ℂ) := mul_left_cancel₀ (by norm_num) h
      exact Fin.ext (Nat.cast_injective h')⟩
  have hrel : AffineRelated z w :=
    ⟨2, 0, by norm_num, fun k => by simp [z, w]⟩
  have horb : orbit z = orbit w := Quot.sound hrel
  have heq : z.val i - z.val j = w.val i - w.val j := by
    rw [← hf z, horb, hf w]
  have hijc : (i.val : ℂ) = (j.val : ℂ) := by
    change (i.val : ℂ) - (j.val : ℂ) = 2 * (i.val : ℂ) - 2 * (j.val : ℂ) at heq
    linear_combination -heq
  exact hij (Fin.ext (Nat.cast_injective hijc))
