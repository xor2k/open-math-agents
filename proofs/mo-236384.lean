import OMAStatements.S_mo_236384

open scoped ComplexConjugate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236384.main) := by
  intro h
  let s : ℂ × ℂ → ℂ × ℂ := fun z => (conj z.2, conj z.1)
  let a : ℂ × ℂ := (Complex.I, -Complex.I)
  have hs_inv (x : ℂ × ℂ) : s (s x) = x := by
    simp [s]
  have hs_add (x y : ℂ × ℂ) : s (x + y) = s x + s y := by
    simp [s]
  have hs_mul (x y : ℂ × ℂ) : s (x * y) = s y * s x := by
    simp [s, mul_comm]
  have hs_smul (c : ℂ) (x : ℂ × ℂ) : s (c • x) = star c • s x := by
    simp [s, smul_eq_mul]
  have hs_norm (x : ℂ × ℂ) : ‖s x‖ = ‖x‖ := by
    simp [s, Prod.norm_def, max_comm]
  have hs_fixed : s a = a := by
    simp [s, a]
  have h_empty (r : spectrum ℝ a) : False := by
    apply (spectrum.mem_iff.mp r.property)
    rw [Prod.isUnit_iff]
    constructor
    · apply isUnit_iff_ne_zero.mpr
      change ((r.val : ℂ) - Complex.I) ≠ 0
      intro heq
      simpa using congrArg Complex.im heq
    · apply isUnit_iff_ne_zero.mpr
      change ((r.val : ℂ) - -Complex.I) ≠ 0
      intro heq
      simpa using congrArg Complex.im heq
  have hzero_one : (0 : C(spectrum ℝ a, ℂ)) = 1 := by
    ext t
    exact (h_empty t).elim
  obtain ⟨φ, -, -⟩ := h (ℂ × ℂ) s hs_inv hs_add hs_mul hs_smul hs_norm a hs_fixed
  apply (zero_ne_one : (0 : ℂ × ℂ) ≠ 1)
  calc
    0 = φ 0 := φ.map_zero'.symm
    _ = φ 1 := congrArg (fun f => φ f) hzero_one
    _ = 1 := φ.map_one'
