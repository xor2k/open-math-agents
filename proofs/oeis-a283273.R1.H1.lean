import OMAReductions.R_oeis_a283273_R1
import Mathlib

private def candidateX (k t z : ℕ) (y : ℤ) : ℤ :=
  (k : ℤ) * (t : ℤ) ^ 2 - 2 * y - 3 * z

private def candidateNorm (k t z : ℕ) (y : ℤ) : ℕ :=
  ((candidateX k t z y) ^ 2 + y ^ 2 + (z : ℤ) ^ 2).toNat

/-- Squared norms obtained by setting `x = k * t ^ 2 - 2 * y - 3 * z` for `k ∈ {1, 2}`,
`0 ≤ t ≤ 5`, `0 ≤ z ≤ 17`, and `-17 ≤ y ≤ 17`. -/
private def candidateNorms : List ℕ :=
  [1, 2].flatMap fun k => (List.range 6).flatMap fun t =>
    (List.range 18).flatMap fun z =>
      (List.range 35).map fun a => candidateNorm k t z ((a : ℤ) - 17)

private def admissible (n : ℕ) : Bool := n % 4 != 0 && n % 8 != 7

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedCoverage :
    ((List.range 301).filter admissible).all candidateNorms.contains = true := by
  decide +kernel

private theorem candidateNorm_spec (k t z : ℕ) (y : ℤ) (hk : k = 1 ∨ k = 2) :
    ∃ (x v : ℤ) (w : ℕ),
      (candidateNorm k t z y : ℤ) = x ^ 2 + v ^ 2 + (w : ℤ) ^ 2 ∧
        ∃ s : ℤ, x + 2 * v + 3 * w = s ^ 2 ∨ x + 2 * v + 3 * w = 2 * s ^ 2 := by
  refine ⟨candidateX k t z y, y, z, ?_, (t : ℤ), ?_⟩
  · exact Int.toNat_of_nonneg (by positivity)
  · have h : candidateX k t z y + 2 * y + 3 * z = (k : ℤ) * (t : ℤ) ^ 2 := by
      unfold candidateX
      ring
    rcases hk with rfl | rfl
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)

theorem OMA.solution : OMA.R_oeis_a283273_R1.H1 := by
  intro n hn h4 h8
  have hAdmissible : n ∈ (List.range 301).filter admissible := by
    simp [admissible, Nat.lt_succ_iff, hn, h4, h8]
  have hNorm : n ∈ candidateNorms :=
    List.contains_iff_mem.mp (List.all_eq_true.mp checkedCoverage n hAdmissible)
  simp only [candidateNorms, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hNorm
  obtain ⟨k, hk, t, _, z, _, a, _, rfl⟩ := hNorm
  exact candidateNorm_spec k t z ((a : ℤ) - 17) hk
