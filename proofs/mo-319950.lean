import OMAStatements.S_mo_319950

open OMA.S_mo_319950

theorem OMA.solution : type_of% @OMA.S_mo_319950.main := by
  intro K L _ _ _ _ _ _ _ _ ψ ν f x
  let N : Lˣ →* Kˣ := Units.map (Algebra.norm K)
  let c : ℂ := (Fintype.card K : ℂ)⁻¹
  let g (t : Lˣ) : ℂ := ψ (Algebra.trace K L (t : L)) * (ν t : ℂ)
  have reindex (u : Kˣ) :
      (∑ t : Lˣ, if N t = N x * u then g t else 0) =
      ∑ y : Lˣ, if N y = u then g (x * y) else 0 := by
    rw [← Equiv.sum_comp (Equiv.mulLeft x) (fun t => if N t = N x * u then g t else 0)]
    change (∑ y : Lˣ, if N (x * y) = N x * u then g (x * y) else 0) = _
    simp only [map_mul, mul_left_cancel_iff]
  have kernel :
      (∑ u : Kˣ, j ψ ν (N x * u) * f u) = c * ∑ y : Lˣ, g (x * y) * f (N y) := by
    change (∑ u : Kˣ, (c * ∑ t : Lˣ, if N t = N x * u then g t else 0) * f u) = _
    simp_rw [reindex, mul_assoc, Finset.sum_mul, ite_mul, zero_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change c * (∑ y : Lˣ, ψ (Algebra.trace K L ((x : L) * y)) * (ν y : ℂ) * f (N y)) =
    (ν x : ℂ)⁻¹ * ∑ u : Kˣ, j ψ ν (N x * u) * f u
  rw [kernel, mul_left_comm ((ν x : ℂ)⁻¹) c, Finset.mul_sum _ _ ((ν x : ℂ)⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [g]
  simp only [map_mul, Units.val_mul]
  symm
  calc
    _ = ((ν x : ℂ)⁻¹ * (ν x : ℂ)) *
        (ψ (Algebra.trace K L ((x : L) * y)) * (ν y : ℂ) * f (N y)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (Units.ne_zero (ν x)), one_mul]
