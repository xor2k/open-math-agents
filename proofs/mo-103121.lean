import OMAStatements.S_mo_103121

open scoped Topology Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_103121.main := by
  intro A _ _ ι b f x T hT
  dsimp only
  -- Right multiplication is continuous and real linear, adapted from `cross_cov` in mo-461786.lean.
  let rightMul (c : A) : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip c
  have commutes (c : A) (v w : A) : rightMul c (v * w) = v * rightMul c w :=
    mul_assoc v w c
  have atUnit (hL : ∀ v w, T (v * w) = v * T w) (v : A) : T v = v * T 1 := by
    simpa only [mul_one] using hL v 1
  constructor
  · constructor
    · intro hL
      have hEq : T = rightMul (T 1) := ContinuousLinearMap.ext (atUnit hL)
      have hDeriv : HasFDerivAt f (rightMul (T 1)) x := by rwa [← hEq]
      exact ⟨T 1, hasFDerivAt_iff_isLittleO_nhds_zero.mp hDeriv⟩
    · rintro ⟨c, hc⟩
      have hDeriv : HasFDerivAt f (rightMul c) x :=
        hasFDerivAt_iff_isLittleO_nhds_zero.mpr hc
      rw [hT.unique hDeriv]
      exact commutes c
  · constructor
    · intro hL i j
      rw [atUnit hL (b i)]
    · intro hC
      have hEq : T = rightMul (T 1) := by
        apply ContinuousLinearMap.coe_injective
        apply b.ext
        intro i
        change T (b i) = b i * T 1
        exact b.repr.injective (Finsupp.ext (hC i))
      have hL := commutes (T 1)
      rwa [← hEq] at hL
