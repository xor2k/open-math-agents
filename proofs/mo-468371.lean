import OMAStatements.S_mo_468371
import Mathlib

open OMA.S_mo_468371

namespace MO468371

theorem vf (q : ℂ × ℂ) : V (fun p : ℂ × ℂ => p.1) q = q.1 * Complex.exp q.2 := by
  simp [V, dx, dy]

theorem uf (q : ℂ × ℂ) : U (fun p : ℂ × ℂ => p.1) q = Complex.exp q.2 := by
  simp [U, dx]

theorem key : ¬ (U (V (fun p : ℂ × ℂ => p.1)) = V (U (fun p : ℂ × ℂ => p.1))) := by
  intro h
  have h0 := congrFun h (0, 0)
  have e1 : U (V (fun p : ℂ × ℂ => p.1)) (0, 0) = 1 := by
    simp only [U, dx, vf]
    simp
  have e2 : V (U (fun p : ℂ × ℂ => p.1)) (0, 0) = -1 := by
    simp only [V, dx, dy, uf]
    simp
  rw [e1, e2] at h0
  norm_num at h0

end MO468371

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  intro h
  exact MO468371.key (h.1 _ differentiable_fst)
