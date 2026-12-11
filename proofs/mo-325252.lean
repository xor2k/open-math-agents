import OMAStatements.S_mo_325252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325252.main) := by
  intro h
  let α : Equiv.Perm Bool → (Bool → ℤ) →+ (Bool → ℤ) := fun g =>
    { toFun := fun f b => f (g⁻¹ b)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h1 : ∀ a, α 1 a = a := fun a => rfl
  have hmul : ∀ g h a, α (g * h) a = α g (α h a) := by
    intro g h a
    ext b
    change a ((g * h)⁻¹ b) = a (h⁻¹ (g⁻¹ b))
    rw [mul_inv_rev]
    rfl
  rcases h (Equiv.Perm Bool) (Bool → ℤ) α h1 hmul with ⟨P, hinv, hfix⟩
  let e1 : Bool → ℤ := fun b => if b then 1 else 0
  let e2 : Bool → ℤ := fun b => if b then 0 else 1
  have hsw : α (Equiv.swap true false) e1 = e2 := by
    ext b
    cases b <;> simp [α, e1, e2]
  have heq : P e2 = P e1 := by
    rw [← hsw]
    exact hinv _ e1
  have hsum : e1 + e2 = 1 := by
    ext b
    cases b <;> simp [e1, e2]
  have hfix1 : ∀ g, α g 1 = 1 := by
    intro g
    ext b
    rfl
  have hP1 : P 1 = 1 := hfix 1 hfix1
  have hadd : P (e1 + e2) = P e1 + P e2 := P.map_add e1 e2
  rw [hsum, hP1, heq] at hadd
  have h0 : (1 : Bool → ℤ) true = (P e1 + P e1) true := congrArg (fun f => f true) hadd
  simp only [Pi.one_apply, Pi.add_apply] at h0
  omega
