import OMAStatements.S_mo_239017

open OMA.S_mo_239017

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have hId : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id' z
  have hSq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      using hasDerivAt_pow 2 z
  have hCube : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by
    simpa only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by rfl]
      using hasDerivAt_pow 3 z
  have hDouble := HasDerivAt.const_mul 2 hSq
  have h₁ : deriv (fun w : ℂ => w - 2 * w ^ 2) z = 1 - 4 * z := by
    calc
      _ = 1 - 2 * (2 * z) := (hId.fun_sub hDouble).deriv
      _ = _ := by ring
  have h₂ : deriv (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2)) z =
      -Complex.I * (1 + 4 * z) := by
    calc
      _ = -Complex.I * (1 + 2 * (2 * z)) :=
        (HasDerivAt.const_mul (-Complex.I) (hId.fun_add hDouble)).deriv
      _ = _ := by ring
  have h₃ : deriv (fun w : ℂ => -2 * Complex.I * w ^ 3) z =
      -6 * Complex.I * z ^ 2 := by
    calc
      _ = (-2 * Complex.I) * (3 * z ^ 2) :=
        (HasDerivAt.const_mul (-2 * Complex.I) hCube).deriv
      _ = _ := by ring
  constructor
  · rw [h₁, h₂, h₃]
    calc
      _ = (1 - 4 * z) ^ 2 + Complex.I ^ 2 * ((1 + 4 * z) ^ 2 + 36 * z ^ 4) := by
        ring
      _ = _ := by
        rw [Complex.I_sq]
        ring
  · norm_num
