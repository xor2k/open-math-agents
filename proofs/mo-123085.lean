import OMAStatements.S_mo_123085

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd _ hR l u
  have hd_ne (i : Fin n) : d i ≠ 0 := (hd i).ne'
  have hmul (i : Fin n) : d i * (R *ᵥ (diagonal d *ᵥ u)) i = (S *ᵥ u) i := by
    rw [mulVec_apply_eq_sum R _ i, mulVec_apply_eq_sum S u i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mulVec_diagonal, hR]
    field_simp [hd_ne i, hd_ne j]
  have hscale (i : Fin n) :
      d i * (l • (diagonal d *ᵥ u)) i =
        (l • (diagonal (fun j => d j ^ 2) *ᵥ u)) i := by
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    ring
  simp only [funext_iff]
  apply forall_congr'
  intro i
  rw [← hmul i, ← hscale i]
  exact ⟨congrArg (d i * ·), mul_left_cancel₀ (hd_ne i)⟩
