import OMAStatements.S_mo_484782
import Mathlib

open OMA.S_mo_484782 in
theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  intro n g
  have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i => Fin.castSucc_lt_last i |>.ne
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    simp only [neighbor] at h
    have h2 := mul_right_cancel h
    have h3 := congrArg (fun f => f (Fin.last n)) h2
    simp only [Equiv.swap_apply_right] at h3
    exact Fin.castSucc_injective _ h3
  · intro i
    refine ⟨?_, ?_⟩
    · simp only [neighbor]
      intro h
      have : Equiv.swap i.castSucc (Fin.last n) = 1 := by simpa using h
      have h5 := congrArg (fun f => f i.castSucc) this
      simp [Equiv.swap_apply_left] at h5
      exact hne i (by simpa using h5.symm)
    · simp [neighbor, ← mul_assoc]
  · simp only [lap, parity, neighbor]
    have : ∀ i : Fin n, (Equiv.Perm.sign g : ℤ) - (Equiv.Perm.sign (Equiv.swap i.castSucc (Fin.last n) * g) : ℤ) = 2 * Equiv.Perm.sign g := by
      intro i
      rw [map_mul, Equiv.Perm.sign_swap (hne i)]
      push_cast
      simp
      ring
    simp [this]
    ring
