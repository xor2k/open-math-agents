import OMAStatements.S_mo_464562
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

theorem OMA.solution : type_of% @OMA.S_mo_464562.main := by
  intro k _ a b E
  let L {m : ℕ} (p : Fin m → (k × k) × (k × k)) :
      (Fin (a + 1) × Fin (b + 1) → k) →ₗ[k] (Fin m → k) :=
    { toFun := E p
      map_add' := by
        intro c d
        funext i
        simp [E, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro t c
        funext i
        simp [E, Finset.mul_sum, mul_assoc] }
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hd : Module.finrank k (Fin (a + 1) × Fin (b + 1) → k) =
        Module.finrank k (Fin ((a + 1) * (b + 1)) → k) := by
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L p) hd).symm.trans (injective_iff_map_eq_zero (L p))
  · intro m hm p
    by_contra! h
    have hi : Function.Injective (L p) := by
      apply (injective_iff_map_eq_zero (L p)).mpr
      intro c hc
      by_contra hn
      exact h c hn hc
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    simp at hl
    exact hm.not_ge hl
  · intro ha hb
    subst a
    subst b
    intro p
    have ev (c : Fin 2 × Fin 1 → k) (i : Fin 2) :
        E p c i = c (0, 0) * (p i).1.1 + c (1, 0) * (p i).1.2 := by
      simp [E, Fintype.sum_prod_type, Fin.sum_univ_two]
    constructor
    · intro h hd
      have aux (x y : k) (h0 : y * (p 0).1.1 - x * (p 0).1.2 = 0)
          (h1 : y * (p 1).1.1 - x * (p 1).1.2 = 0) : y = 0 ∧ x = 0 := by
        let c : Fin 2 × Fin 1 → k := fun j => if j.1 = 0 then y else -x
        have hc : E p c = 0 := by
          funext i
          rw [ev]
          fin_cases i
          · simpa [c, sub_eq_add_neg] using h0
          · simpa [c, sub_eq_add_neg] using h1
        have hz := h c hc
        exact ⟨by simpa [c] using congrFun hz (0, 0),
          by simpa [c] using congrFun hz (1, 0)⟩
      obtain ⟨hy, hx⟩ := aux (p 0).1.1 (p 0).1.2 (by ring)
        (by linear_combination -hd)
      obtain ⟨hy', hx'⟩ := aux (p 1).1.1 (p 1).1.2 (by linear_combination hd)
        (by ring)
      have hz := h (fun _ => 1) (by
        funext i
        rw [ev]
        fin_cases i <;> simp [hx, hy, hx', hy'])
      exact one_ne_zero (show (1 : k) = 0 from congrFun hz (0, 0))
    · intro hd c hc
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      rw [ev, Pi.zero_apply] at h0 h1
      funext j
      obtain ⟨i, j⟩ := j
      fin_cases j
      change c (i, 0) = 0
      apply mul_left_cancel₀ hd
      rw [mul_zero]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
      rcases hi with rfl | rfl
      · linear_combination (p 1).1.2 * h0 - (p 0).1.2 * h1
      · linear_combination (p 0).1.1 * h1 - (p 1).1.1 * h0
