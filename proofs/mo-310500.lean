import OMAStatements.S_mo_310500

/-!
# Semigroup domination for bundle heat kernels, discrete model

Source: https://mathoverflow.net/questions/310500
Credit: @Kay0k1

The positivity of the scalar heat kernel has no literal analogue in a
Hermitian bundle, but it survives as domination (Kato, Hess-Schrader-
Uhlenbrock): the bundle heat flow of s is pointwise dominated in norm by the
scalar heat flow of the norm of s. main proves this in a discrete-time model:
sections over finitely many points with fibre a complex inner product space
E, a step operator with nonnegative weights W and isometric parallel
transports U i j, and the scalar step with the same weights. The scalar
semigroup preserves nonnegativity, and for every k the k-th power of the
twisted step is dominated in norm by the k-th power of the scalar step
applied to the pointwise norm. Discrete model only; the continuous heat
kernel on noncompact Riemannian manifolds is not formalized.
-/

open OMA.S_mo_310500

theorem OMA.solution : type_of% @OMA.S_mo_310500.main := by
  intro n E _ _ W U hW
  have mono : ∀ f g : Fin n → ℝ, (∀ i, f i ≤ g i) → ∀ i, scal W f i ≤ scal W g i := by
    intro f g h i
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hW i j)
  refine ⟨?_, ?_⟩
  · intro k
    induction k with
    | zero => intro f hf i; exact hf i
    | succ k ih =>
      intro f hf i
      rw [Function.iterate_succ_apply']
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (ih f hf j)
  · intro k
    induction k with
    | zero => intro v i; simp
    | succ k ih =>
      intro v i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc ‖twist W U ((twist W U)^[k] v) i‖
          ≤ ∑ j, ‖(W i j : ℂ) • U i j (((twist W U)^[k] v) j)‖ := norm_sum_le _ _
        _ = ∑ j, W i j * ‖((twist W U)^[k] v) j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, LinearIsometry.norm_map, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hW i j)]
        _ ≤ scal W ((scal W)^[k] (fun j => ‖v j‖)) i :=
          mono _ _ (fun j => ih v j) i
