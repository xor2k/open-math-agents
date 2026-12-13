import OMAStatements.S_mo_429024

theorem OMA.solution : type_of% @OMA.S_mo_429024.main := by
  intro H _ _ m X Xstar hadj L
  have form (u v : H) :
      inner ℝ u (L v) = ∑ i : Fin m, inner ℝ (X i u) (X i v) := by
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, inner_sum, hadj]
  have symmL (u v : H) : inner ℝ (L u) v = inner ℝ u (L v) := by
    rw [real_inner_comm v (L u), form, form]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have quad (u : H) : inner ℝ (L u) u = ∑ i : Fin m, ‖X i u‖ ^ 2 := by
    rw [symmL, form]
    simp only [real_inner_self_eq_norm_sq]
  have pos (u : H) : 0 ≤ inner ℝ (L u) u := by
    rw [quad]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨symmL, fun u => ⟨quad u, pos u⟩, ?_⟩
  intro lam u hu heig
  have h := pos u
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  exact nonneg_of_mul_nonneg_left h (pow_pos (norm_pos_iff.mpr hu) 2)
