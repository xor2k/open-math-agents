import OMAStatements.S_mo_268308

open OMA.S_mo_268308

private theorem transport_rebase {V : Type} [Quiver V] (d : V → ℕ)
    (A : Rep d) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ)
    {i j : V} (p : Quiver.Path i j) :
    transport d (rebase d A g) p = (g j).val * transport d A p * (g i)⁻¹.val := by
  induction p with
  | nil =>
    simp only [transport, Matrix.mul_one, Units.mul_inv]
  | @cons j k p e ih =>
    rw [transport, transport, ih]
    unfold rebase
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g j)⁻¹.val (g j).val, (g j).inv_mul, Matrix.one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_268308.main := by
  intro V _ d A g v p _ _
  rw [transport_rebase d A g p]
  have hchar :
      ((g v).val * transport d A p * (g v)⁻¹.val).charpoly = (transport d A p).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (g v).inv_mul, Matrix.one_mul]
  unfold spectral
  rw [hchar]
