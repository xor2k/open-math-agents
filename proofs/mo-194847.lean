import OMAStatements.S_mo_194847

theorem OMA.solution : type_of% @OMA.S_mo_194847.main := by
  classical
  intro 𝕜 E ι _ _ _ _ c A v hv hc i j hij z hz
  obtain ⟨hunit, hangle, htight⟩ := hv
  have hnorm : ‖inner 𝕜 (v i) (v j)‖ = c := hangle i j hij
  have hne : inner 𝕜 (v i) (v j) ≠ 0 := by
    intro hzero
    exact hc.ne (by simpa [hzero] using hnorm)
  let u : ι → 𝕜 := fun k => if k = j then z / inner 𝕜 (v i) (v j) else 1
  have hu (k : ι) : ‖u k‖ = 1 := by
    by_cases hkj : k = j
    · simpa [u, hkj, norm_div, hz, hnorm] using div_self hc.ne'
    · simp [u, hkj]
  have hone (k : ι) (hkj : k ≠ j) : u k = 1 := if_neg hkj
  refine ⟨u, hu, hone, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    rw [norm_smul, hu, hunit, one_mul]
  · intro k l hkl
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
      hu, hu, one_mul, one_mul]
    exact hangle k l hkl
  · intro x
    simpa only [inner_smul_left, norm_mul, RCLike.norm_conj, hu, one_mul] using htight x
  · rw [hone i hij, one_smul, inner_smul_right]
    simpa [u] using div_mul_cancel₀ z hne
