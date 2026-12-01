import OMAStatements.S_mo_451001

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_451001.main := by
  intro n F
  let P : MvPolynomial (Option (Fin n)) ℝ := X none
  let G : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ
    | none => 0
    | some i => rename some (F i)
  let extend (x : Fin n → ℝ) : Option (Fin n) → ℝ
    | none => 0
    | some i => x i
  let e : (Fin n → ℝ) ≃ₜ {x // eval x P = 0} :=
    { toFun := fun x => ⟨extend x, eval_X none⟩
      invFun := fun x i => x.val (some i)
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        cases i with
        | none => exact (by simpa only [P, eval_X] using x.property : x.val none = 0).symm
        | some i => rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        cases i with
        | none => exact continuous_const
        | some i => exact continuous_apply i
      continuous_invFun := continuous_pi fun i =>
        (continuous_apply (some i)).comp continuous_subtype_val }
  have eval_some (x : Fin n → ℝ) (i : Fin n) :
      eval (e x).val (G (some i)) = eval x (F i) := by
    change eval (extend x) (rename some (F i)) = eval x (F i)
    rw [eval_rename]
    rfl
  refine ⟨G, P, e, X_ne_zero none, ?_⟩
  intro J γ
  refine ⟨?_, ?_⟩
  · constructor
    · intro h t ht i
      cases i with
      | none =>
        change HasDerivWithinAt (fun _ => (0 : ℝ)) (eval (extend (γ t)) 0) J t
        rw [map_zero]
        exact hasDerivWithinAt_const t J 0
      | some i =>
        rw [eval_some]
        exact h t ht i
    · intro h t ht i
      rw [← eval_some (γ t) i]
      exact h t ht (some i)
  · rw [e.image_closure, Set.image_image]
