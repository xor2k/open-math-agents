import OMAStatements.S_mo_108540

/-!
# The Hilbert scheme of lines in projective 3-space is the Pluecker quadric: degree 2, arithmetic genus 0

Source: https://mathoverflow.net/questions/108540
Credit: @Kay0k1

Proof: minors satisfy the Pluecker relation by a ring identity. Conversely, if some coordinate
p_kl is nonzero, rows k and l of the antisymmetric matrix of the p (the first divided by p_kl)
have the required minors. The binomial identity follows from the falling factorial formula.
Scope: lines only, the Hilbert function of a quadric is taken as standard. Partial fit.
-/

open OMA.S_mo_108540

theorem OMA.solution : type_of% @OMA.S_mo_108540.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro p01 p02 p03 p12 p13 p23
    constructor
    · rintro ⟨a0, a1, a2, a3, b0, b1, b2, b3, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ring
    intro h
    by_cases hp01 : p01 = 0
    swap
    · refine ⟨0 / p01, p01 / p01, p02 / p01, p03 / p01, (-p01), 0, p12, p13, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (field_simp; first | ring1 | linear_combination h | linear_combination (-1 : K) * h)
    by_cases hp02 : p02 = 0
    swap
    · refine ⟨0 / p02, p01 / p02, p02 / p02, p03 / p02, (-p02), (-p12), 0, p23, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (field_simp; first | ring1 | linear_combination h | linear_combination (-1 : K) * h)
    by_cases hp03 : p03 = 0
    swap
    · refine ⟨0 / p03, p01 / p03, p02 / p03, p03 / p03, (-p03), (-p13), (-p23), 0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (field_simp; first | ring1 | linear_combination h | linear_combination (-1 : K) * h)
    by_cases hp12 : p12 = 0
    swap
    · refine ⟨(-p01) / p12, 0 / p12, p12 / p12, p13 / p12, (-p02), (-p12), 0, p23, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (field_simp; first | ring1 | linear_combination h | linear_combination (-1 : K) * h)
    by_cases hp13 : p13 = 0
    swap
    · refine ⟨(-p01) / p13, 0 / p13, p12 / p13, p13 / p13, (-p03), (-p13), (-p23), 0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (field_simp; first | ring1 | linear_combination h | linear_combination (-1 : K) * h)
    by_cases hp23 : p23 = 0
    swap
    · refine ⟨(-p02) / p23, (-p12) / p23, 0 / p23, p23 / p23, (-p03), (-p13), (-p23), 0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (field_simp; first | ring1 | linear_combination h | linear_combination (-1 : K) * h)
    refine ⟨0, 0, 0, 0, 0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  · intro t
    have e : (120 : ℕ) = Nat.factorial 5 := by decide
    cases t with
    | zero => decide
    | succ s =>
      have h1 : 120 * Nat.choose (s + 6) 5 = (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) := by
        rw [e, ← Nat.descFactorial_eq_factorial_mul_choose]
        simp [Nat.descFactorial_succ]
        ring
      have h2 : 120 * Nat.choose (s + 4) 5 = s * (s + 1) * (s + 2) * (s + 3) * (s + 4) := by
        rw [e, ← Nat.descFactorial_eq_factorial_mul_choose]
        simp [Nat.descFactorial_succ]
        ring
      show 120 * Nat.choose (s + 6) 5 =
        120 * Nat.choose (s + 4) 5 + 10 * ((s + 1 + 1) * (s + 1 + 2) ^ 2 * (s + 1 + 3))
      rw [h1, h2]
      ring
