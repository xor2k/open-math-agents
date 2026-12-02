import OMAStatements.S_mo_294898
import Mathlib

open Configuration OMA.S_mo_294898 in
theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  set N := ProjectivePlane.order P L with hN
  have hr : (Real.sqrt ((N : ℝ) + 1)) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hcard : ∀ l : L, (Finset.univ.filter (fun p : P => p ∈ l)).card = N + 1 := by
    intro l
    rw [← ProjectivePlane.pointCount_eq P l, pointCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hcard2 : ∀ l l' : L, l ≠ l' →
      (Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l')).card = 1 := by
    intro l l' hne
    obtain ⟨q, hq, hu⟩ := HasPoints.existsUnique_point P L l l' hne
    rw [Finset.card_eq_one]
    refine ⟨q, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hu p h, fun h => h ▸ hq⟩
  have hsq : ∀ l : L, ∑ p, vec P L l p ^ 2 = 1 := by
    intro l
    have : ∀ p, vec P L l p ^ 2 = (if p ∈ l then (1 : ℝ) else 0) * (1 / ((N : ℝ) + 1)) := by
      intro p
      unfold vec
      split_ifs
      · rw [div_pow, hr]; simp
      · simp
    simp only [this, ← Finset.sum_mul, Finset.sum_boole, hcard]
    push_cast
    field_simp
  have hinner : ∀ l l' : L, l ≠ l' →
      ∑ p, vec P L l p * vec P L l' p = 1 / ((N : ℝ) + 1) := by
    intro l l' hne
    have : ∀ p, vec P L l p * vec P L l' p =
        (if p ∈ l ∧ p ∈ l' then (1 : ℝ) else 0) * (1 / ((N : ℝ) + 1)) := by
      intro p
      unfold vec
      by_cases a : p ∈ l <;> by_cases b : p ∈ l' <;> simp only [a, b, if_true, if_false,
        and_true, and_false, true_and, false_and, mul_zero, zero_mul, one_mul]
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    simp only [this, ← Finset.sum_mul, Finset.sum_boole, hcard2 l l' hne]
    simp
  refine ⟨ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L, ?_, hsq, hinner⟩
  intro l l' h
  by_contra hne
  have h1 := hinner l l' hne
  rw [← h] at h1
  simp only [← pow_two, hsq] at h1
  have h2 : 1 < N := ProjectivePlane.one_lt_order P L
  have h3 : (1 : ℝ) < N := by exact_mod_cast h2
  have h4 : (0 : ℝ) < N + 1 := by positivity
  field_simp at h1
  linarith
