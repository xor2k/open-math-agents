import OMAStatements.S_mo_402419

/--
The semidirect product `A ⋊[φ] Multiplicative (ZMod 2)`, where the generator acts by inversion,
is commutative if and only if every element of `A` squares to `1`.
-/
theorem OMA.solution : type_of% @OMA.S_mo_402419.main := by
  intro A _ φ hφ
  constructor
  · intro hcomm a
    have h := congrArg SemidirectProduct.left
      (hcomm ⟨a, 1⟩ ⟨1, Multiplicative.ofAdd 1⟩)
    simp only [SemidirectProduct.mul_left, map_one, mul_one, one_mul, hφ,
      MulEquiv.inv_apply] at h
    calc
      a * a = a * a⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel a
  · intro ha x y
    have hφ_triv : ∀ (g : Multiplicative (ZMod 2)) (a : A), φ g a = a := by
      intro g a
      have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
        rcases g with ⟨_ | _ | n, hn⟩
        · left; rfl
        · right; rfl
        · simp at hn
      rcases hg with rfl | rfl
      · simp
      · simp only [hφ, MulEquiv.inv_apply]
        exact inv_eq_of_mul_eq_one_right (ha a)
    ext
    · simp [SemidirectProduct.mul_left, hφ_triv, mul_comm]
    · simp [SemidirectProduct.mul_right, mul_comm]
