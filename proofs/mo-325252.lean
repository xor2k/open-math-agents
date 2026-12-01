import OMAStatements.S_mo_325252

/-- Swapping two coordinates forces the image of the diagonal basis sum to be even. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325252.main) := by
  intro h
  let α (g : Equiv.Perm (Fin 2)) : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) :=
    { toFun := fun v i => v (g⁻¹ i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h_one (v : Fin 2 → ℤ) : α 1 v = v := by
    funext i
    rfl
  have h_mul (g k : Equiv.Perm (Fin 2)) (v : Fin 2 → ℤ) :
      α (g * k) v = α g (α k v) := by
    funext i
    change v ((g * k)⁻¹ i) = v (k⁻¹ (g⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
  obtain ⟨P, h_invariant, h_fixed⟩ := h (Equiv.Perm (Fin 2)) (Fin 2 → ℤ) α h_one h_mul
  let e : Fin 2 → ℤ := ![1, 0]
  let f : Fin 2 → ℤ := ![0, 1]
  have h_swap : α (Equiv.swap 0 1) e = f := by
    funext i
    fin_cases i <;> decide
  have h_same : P f = P e := by
    rw [← h_swap]
    exact h_invariant _ _
  have h_sum : e + f = (fun _ => 1) := by
    funext i
    fin_cases i <;> decide
  have h_diagonal : P (e + f) = e + f :=
    h_fixed _ (by rw [h_sum]; intro g; rfl)
  have h_double : P e + P e = (fun _ => 1) := by
    calc
      P e + P e = P (e + f) := by rw [map_add, h_same]
      _ = e + f := h_diagonal
      _ = (fun _ => 1) := h_sum
  have h_first := congrFun h_double (0 : Fin 2)
  change P e 0 + P e 0 = 1 at h_first
  omega
