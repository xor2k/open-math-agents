import OMAStatements.S_arxiv_2205_11167

open OMA.S_arxiv_2205_11167

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x boundary
  let k : ℤ := ⌊x / 2⌋
  let u : ℝ := x - 2 * k
  have hu₀ : 0 ≤ u := by
    dsimp [u, k]
    linarith only [Int.floor_le (x / 2)]
  have hu₂ : u < 2 := by
    dsimp [u, k]
    linarith only [Int.lt_floor_add_one (x / 2)]
  have exterior (s : SpinalSphere) (hs : s ∈ spinalSpheres) : s.Exterior u 0 0 := by
    simpa only [mul_zero, add_zero] using boundary k s hs
  have hsq : (u - 1)^2 ≤ (1 : ℝ)^2 :=
    sq_le_sq' (by linarith only [hu₀]) (by linarith only [hu₂])
  have hHorizontal : ((u - 1)^2 + 1)^2 ≤ (2 : ℝ)^2 :=
    sq_le_sq' (by nlinarith only [sq_nonneg (u - 1)]) (by linarith only [hsq])
  by_cases hu₁ : u ≤ 1
  · have hB := exterior sphereB (by simp [spinalSpheres])
    norm_num [SpinalSphere.Exterior, sphereB] at hB
    have hVertical : (2 * u)^2 ≤ (2 : ℝ)^2 :=
      sq_le_sq' (by linarith only [hu₀]) (by linarith only [hu₁])
    nlinarith only [hB, hHorizontal, hVertical]
  · have hu₁' : 1 < u := lt_of_not_ge hu₁
    have hBInv := exterior sphereBInv (by simp [spinalSpheres])
    norm_num [SpinalSphere.Exterior, sphereBInv] at hBInv
    have hVertical : (2 * u - 4)^2 ≤ (2 : ℝ)^2 :=
      sq_le_sq' (by linarith only [hu₁']) (by linarith only [hu₂])
    nlinarith only [hBInv, hHorizontal, hVertical]
