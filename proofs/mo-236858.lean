import OMAStatements.S_mo_236858

/-!
Source: https://mathoverflow.net/questions/236858
Credit: @Kay0k1

Local quotient model of a terminal threefold point: the cyclic quotient singularity 1/r(1,-1,a) with gcd(a,r) = 1 (the shape of all terminal cyclic quotient threefold singularities by Morrison-Stevens). Proved: for a primitive r-th root of unity z in a field K and 0 < k < r, a point (x,y,z') fixed by the k-th power of the generator acting with weights (1,-1,a) is the origin, so the action is free away from the origin and the quotient singularity is isolated. Scope: only this freeness statement; terminality (Reid-Tai criterion), the Mori fibration over P^1 and the classification of singular fibers are not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236858.main := by
  intro K _ r a k ζ hζ hcop hk0 hkr x y z hx hy hz
  have ndvd : ¬ r ∣ k := fun h => absurd (Nat.le_of_dvd hk0 h) (by omega)
  have key : ∀ c w : K, c ≠ 1 → c * w = w → w = 0 := by
    intro c w hc h
    have h0 : (c - 1) * w = 0 := by rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc)
  have hk1 : ζ ^ k ≠ 1 := fun h => ndvd ((hζ.pow_eq_one_iff_dvd k).mp h)
  have hak1 : ζ ^ (a * k) ≠ 1 := fun h =>
    ndvd (hcop.symm.dvd_of_dvd_mul_left ((hζ.pow_eq_one_iff_dvd (a * k)).mp h))
  exact ⟨key _ x hk1 hx, key _ y (fun h => hk1 (inv_eq_one.mp h)) hy, key _ z hak1 hz⟩
