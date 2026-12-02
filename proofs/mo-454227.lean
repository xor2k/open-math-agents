import OMAStatements.S_mo_454227
import Mathlib

namespace Helper454227

theorem no_sq (x : ℚ) : x ^ 2 ≠ 1 / 3 := by
  intro h
  have h1 : IsSquare ((3 : ℕ) : ℚ) := ⟨3 * x, by push_cast; linear_combination (-9) * h⟩
  rw [Rat.isSquare_natCast_iff] at h1
  obtain ⟨r, hr⟩ := h1
  have : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

theorem disproofAux : ¬ (∀ n : ℕ, 2 ≤ n →
      ∃ nodes weights : Fin (2*(n/2)) → ℚ,
        ∀ k : ℕ, k ≤ n →
          (∑ i : Fin (2*(n/2)), weights i * (nodes i)^k) =
            if Even k then (2:ℚ)/(k+1) else 0) := by
  intro H
  obtain ⟨nd, w, hk⟩ := H 3 (by norm_num)
  have h0 := hk 0 (by norm_num)
  have h1 := hk 1 (by norm_num)
  have h2 := hk 2 (by norm_num)
  have h3 := hk 3 (by norm_num)
  have e3 : ¬ Even 3 := by decide
  simp [Fin.sum_univ_two, e3] at h0 h1 h2 h3
  have e2 : nd 0 * nd 1 = -1 / 3 := by
    linear_combination (-1 / 2) * (nd 0 * nd 1 * h0 - (nd 0 + nd 1) * h1 + h2)
  have e1 : nd 0 + nd 1 = 0 := by
    have : (nd 0 + nd 1) * (2 / 3) = 0 := by
      linear_combination (h3 - (nd 0 + nd 1) * h2 + nd 0 * nd 1 * h1)
    linarith
  apply no_sq (nd 0)
  have : nd 1 = - nd 0 := by linarith
  rw [this] at e2
  linarith


end Helper454227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454227.main) := Helper454227.disproofAux
