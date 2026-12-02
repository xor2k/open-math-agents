import OMAStatements.S_mo_157673
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := by
  intro h
  obtain ⟨c, C, X₀, hc, hC, hX⟩ := h 1 (MvPolynomial.X 0) 1 one_pos
    (by rw [MvPolynomial.totalDegree_X]; norm_num) one_pos
  rw [MvPolynomial.totalDegree_X] at hX
  set S : Set (Fin 1 → ℤ) := Set.pi Set.univ (fun _ => Set.Icc (-2) 2) with hS
  have hfin : S.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  have hb : ∀ X : ℝ, OMA.S_mo_157673.count (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) X 1 ≤ S.ncard := by
    intro X
    apply Set.ncard_le_ncard _ hfin
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [hS, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro i
    have := hx.2.2.2 i
    rw [abs_le] at this
    constructor
    · have : ((-2 : ℤ) : ℝ) ≤ (x i : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((x i : ℤ) : ℝ) ≤ ((2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  set N : ℝ := (S.ncard : ℝ)
  have h1 := (hX (max X₀ ((N + 1) / c)) (le_max_left _ _)).1
  have h2 : (OMA.S_mo_157673.count (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) (max X₀ ((N + 1) / c)) 1 : ℝ) ≤ N := by
    exact Nat.cast_le.mpr (hb _)
  simp only [Nat.cast_one, div_one, Real.rpow_one] at h1
  have h3 : c * ((N + 1) / c) ≤ c * max X₀ ((N + 1) / c) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at h3
  linarith
