import OMAStatements.S_mo_357900

theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro H G _ _ _ π _ hcentral g hg x hx
  have lift_order (y : H) (hy : π y = g) : orderOf y = 2 * orderOf (y ^ 2) := by
    have hdvd : 2 ∣ orderOf y := by
      simpa only [hy, hg] using orderOf_map_dvd π y
    rw [orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) hdvd, Nat.mul_div_cancel' hdvd]
  have lift_mul (k : π.ker) : π (x * (k : H)) = g := by
    rw [map_mul, hx, MonoidHom.mem_ker.mp k.property, mul_one]
  have lift_sq (k : π.ker) : (x * (k : H)) ^ 2 = x ^ 2 * (k : H) ^ 2 := by
    have hc : Commute x (k : H) := Subgroup.mem_center_iff.mp (hcentral k.property) x
    exact hc.mul_pow 2
  refine ⟨?_, lift_order x hx, ?_⟩
  · rw [MonoidHom.mem_ker, map_pow, hx, ← hg, pow_orderOf_eq_one]
  · ext n
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hk : x⁻¹ * y ∈ π.ker := MonoidHom.mem_ker.mpr (by simp [hx, hy])
      refine ⟨⟨x⁻¹ * y, hk⟩, ?_⟩
      rw [← lift_sq, ← lift_order _ (lift_mul _)]
      simp
    · rintro ⟨k, rfl⟩
      exact ⟨x * (k : H), lift_mul k, by rw [lift_order _ (lift_mul k), lift_sq k]⟩
