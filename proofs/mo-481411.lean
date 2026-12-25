import OMAStatements.S_mo_481411

/-!
Source: https://mathoverflow.net/questions/481411
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Lens space L(p) = S^1/Z_p fiber: every point of the circle lies within pi/p of an orbit point of the 2pi/p lattice, i.e. the quotient circle has diameter at most pi/p. Diameter bound only; filling radius itself is not formalized.
-/

theorem helper_481411 (p : ℕ) (hp : 0 < p) (x : ℝ) :
    ∃ k : ℤ, |x - k * (2*Real.pi/p)| ≤ Real.pi/p := by
  have hc : 0 < 2*Real.pi/p := by positivity
  refine ⟨round (x / (2*Real.pi/p)), ?_⟩
  have h1 := abs_sub_round (x / (2*Real.pi/p))
  have : x - round (x / (2*Real.pi/p)) * (2*Real.pi/p)
      = (x / (2*Real.pi/p) - round (x / (2*Real.pi/p))) * (2*Real.pi/p) := by
    field_simp
  rw [this, abs_mul, abs_of_pos hc]
  calc _ ≤ 1/2 * (2*Real.pi/p) := by gcongr
    _ = Real.pi/p := by ring

theorem OMA.solution : type_of% @OMA.S_mo_481411.main := @helper_481411
