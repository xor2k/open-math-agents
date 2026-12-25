import OMAStatements.S_mo_282398

namespace OMA.S_mo_282398

open Matrix

lemma sol0 (A B : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ)
    (h : ∀ x u : Fin 3 → ℂ, D 0 A B x u = c * F 0 x u) :
    A 0 0 = c - 2 * B 0 0 ∧ A 0 1 = 0 ∧ B 0 1 = 0 ∧ A 0 2 = 0 ∧ B 0 2 = 0 ∧ A 1 0 = 0 ∧ B 1 0 = 0 ∧ A 1 1 = c - 2 * B 1 1 ∧ A 1 2 = 0 ∧ B 1 2 = 0 ∧ A 2 0 = 0 ∧ B 2 0 = 0 ∧ A 2 1 = 0 ∧ B 2 1 = 0 ∧ A 2 2 = c - 2 * B 2 2 := by
  have e0 := h ![1, 0, 0] ![1, 0, 0]
  have e1 := h ![1, 0, 0] ![0, 1, 0]
  have e2 := h ![1, 0, 0] ![0, 0, 1]
  have e3 := h ![1, 0, 0] ![0, 1, 1]
  have e4 := h ![1, 0, 0] ![1, 0, 1]
  have e5 := h ![1, 0, 0] ![1, 1, 0]
  have e6 := h ![0, 1, 0] ![1, 0, 0]
  have e7 := h ![0, 1, 0] ![0, 1, 0]
  have e8 := h ![0, 1, 0] ![0, 0, 1]
  have e9 := h ![0, 1, 0] ![0, 1, 1]
  have e10 := h ![0, 1, 0] ![1, 0, 1]
  have e11 := h ![0, 1, 0] ![1, 1, 0]
  have e12 := h ![0, 0, 1] ![1, 0, 0]
  have e13 := h ![0, 0, 1] ![0, 1, 0]
  have e14 := h ![0, 0, 1] ![0, 0, 1]
  have e15 := h ![0, 0, 1] ![0, 1, 1]
  have e16 := h ![0, 0, 1] ![1, 0, 1]
  have e17 := h ![0, 0, 1] ![1, 1, 0]
  simp [D, F, Fx, Fu, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1) * e0
  · linear_combination (1) * e6
  · linear_combination (-1/2) * e0 + (-1/2) * e1 + (1/2) * e5
  · linear_combination (1) * e12
  · linear_combination (-1/2) * e0 + (-1/2) * e2 + (1/2) * e4
  · linear_combination (1) * e1
  · linear_combination (-1/2) * e6 + (-1/2) * e7 + (1/2) * e11
  · linear_combination (1) * e7
  · linear_combination (1) * e13
  · linear_combination (-1/2) * e7 + (-1/2) * e8 + (1/2) * e9
  · linear_combination (1) * e2
  · linear_combination (-1/2) * e12 + (-1/2) * e14 + (1/2) * e16
  · linear_combination (1) * e8
  · linear_combination (-1/2) * e13 + (-1/2) * e14 + (1/2) * e15
  · linear_combination (1) * e14

lemma sol1 (A B : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ)
    (h : ∀ x u : Fin 3 → ℂ, D 1 A B x u = c * F 1 x u) :
    A 0 1 = 0 ∧ B 0 1 = 0 ∧ A 0 2 = 0 ∧ B 0 2 = 0 ∧ A 1 0 = 0 ∧ B 1 0 = 0 ∧ A 1 2 = 0 ∧ B 1 2 = 0 ∧ A 2 0 = 0 ∧ B 2 0 = 0 ∧ A 2 1 = 0 ∧ B 2 1 = 0 ∧ A 1 1 = A 0 0 ∧ B 1 1 = B 0 0 ∧ A 2 2 = A 0 0 ∧ B 2 2 = B 0 0 ∧ c = A 0 0 + 2 * B 0 0 := by
  have e0 := h ![1, 0, 0] ![1, 0, 0]
  have e1 := h ![1, 0, 0] ![0, 1, 0]
  have e2 := h ![1, 0, 0] ![0, 0, 1]
  have e3 := h ![1, 0, 0] ![0, 1, 1]
  have e4 := h ![1, 0, 0] ![1, 0, 1]
  have e5 := h ![1, 0, 0] ![1, 1, 0]
  have e6 := h ![0, 1, 0] ![1, 0, 0]
  have e7 := h ![0, 1, 0] ![0, 1, 0]
  have e8 := h ![0, 1, 0] ![0, 0, 1]
  have e9 := h ![0, 1, 0] ![0, 1, 1]
  have e10 := h ![0, 1, 0] ![1, 0, 1]
  have e11 := h ![0, 1, 0] ![1, 1, 0]
  have e12 := h ![0, 0, 1] ![1, 0, 0]
  have e13 := h ![0, 0, 1] ![0, 1, 0]
  have e14 := h ![0, 0, 1] ![0, 0, 1]
  have e15 := h ![0, 0, 1] ![0, 1, 1]
  have e16 := h ![0, 0, 1] ![1, 0, 1]
  have e17 := h ![0, 0, 1] ![1, 1, 0]
  simp [D, F, Fx, Fu, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (3/14) * e0 + (3/14) * e1 + (3/14) * e2 + (-3/14) * e5 + (13/14) * e6 + (-1/14) * e7 + (-1/14) * e8 + (1/14) * e9 + (5/14) * e12 + (5/14) * e13 + (5/14) * e14 + (-5/14) * e16
  · linear_combination (-5/14) * e0 + (-5/14) * e1 + (-5/14) * e2 + (5/14) * e5 + (-3/14) * e6 + (-3/14) * e7 + (-3/14) * e8 + (3/14) * e9 + (1/14) * e12 + (1/14) * e13 + (1/14) * e14 + (-1/14) * e16
  · linear_combination (3/14) * e0 + (3/14) * e1 + (3/14) * e2 + (-3/14) * e4 + (5/14) * e6 + (5/14) * e7 + (5/14) * e8 + (-5/14) * e11 + (13/14) * e12 + (-1/14) * e13 + (-1/14) * e14 + (1/14) * e15
  · linear_combination (-5/14) * e0 + (-5/14) * e1 + (-5/14) * e2 + (5/14) * e4 + (1/14) * e6 + (1/14) * e7 + (1/14) * e8 + (-1/14) * e11 + (-3/14) * e12 + (-3/14) * e13 + (-3/14) * e14 + (3/14) * e15
  · linear_combination (-1/14) * e0 + (13/14) * e1 + (-1/14) * e2 + (1/14) * e4 + (3/14) * e6 + (3/14) * e7 + (3/14) * e8 + (-3/14) * e11 + (5/14) * e12 + (5/14) * e13 + (5/14) * e14 + (-5/14) * e15
  · linear_combination (-3/14) * e0 + (-3/14) * e1 + (-3/14) * e2 + (3/14) * e4 + (-5/14) * e6 + (-5/14) * e7 + (-5/14) * e8 + (5/14) * e11 + (1/14) * e12 + (1/14) * e13 + (1/14) * e14 + (-1/14) * e15
  · linear_combination (5/14) * e0 + (5/14) * e1 + (5/14) * e2 + (-5/14) * e5 + (3/14) * e6 + (3/14) * e7 + (3/14) * e8 + (-3/14) * e9 + (-1/14) * e12 + (13/14) * e13 + (-1/14) * e14 + (1/14) * e16
  · linear_combination (1/14) * e0 + (1/14) * e1 + (1/14) * e2 + (-1/14) * e5 + (-5/14) * e6 + (-5/14) * e7 + (-5/14) * e8 + (5/14) * e9 + (-3/14) * e12 + (-3/14) * e13 + (-3/14) * e14 + (3/14) * e16
  · linear_combination (-1/14) * e0 + (-1/14) * e1 + (13/14) * e2 + (1/14) * e5 + (5/14) * e6 + (5/14) * e7 + (5/14) * e8 + (-5/14) * e9 + (3/14) * e12 + (3/14) * e13 + (3/14) * e14 + (-3/14) * e16
  · linear_combination (-3/14) * e0 + (-3/14) * e1 + (-3/14) * e2 + (3/14) * e5 + (1/14) * e6 + (1/14) * e7 + (1/14) * e8 + (-1/14) * e9 + (-5/14) * e12 + (-5/14) * e13 + (-5/14) * e14 + (5/14) * e16
  · linear_combination (5/14) * e0 + (5/14) * e1 + (5/14) * e2 + (-5/14) * e4 + (-1/14) * e6 + (-1/14) * e7 + (13/14) * e8 + (1/14) * e11 + (3/14) * e12 + (3/14) * e13 + (3/14) * e14 + (-3/14) * e15
  · linear_combination (1/14) * e0 + (1/14) * e1 + (1/14) * e2 + (-1/14) * e4 + (-3/14) * e6 + (-3/14) * e7 + (-3/14) * e8 + (3/14) * e11 + (-5/14) * e12 + (-5/14) * e13 + (-5/14) * e14 + (5/14) * e15
  · linear_combination (-1/3) * e0 + (2/3) * e1 + (2/3) * e2 + (-2/3) * e3 + (-2/3) * e6 + (1/3) * e7 + (-2/3) * e8 + (2/3) * e10
  · linear_combination (-1/3) * e0 + (-1/3) * e1 + (-1/3) * e2 + (1/3) * e3 + (1/3) * e6 + (1/3) * e7 + (1/3) * e8 + (-1/3) * e10
  · linear_combination (1/3) * e0 + (4/3) * e1 + (4/3) * e2 + (-4/3) * e3 + (2/3) * e6 + (2/3) * e7 + (2/3) * e8 + (-2/3) * e10 + (1) * e14
  · linear_combination (-2/3) * e0 + (-2/3) * e1 + (-2/3) * e2 + (2/3) * e3 + (-1/3) * e6 + (-1/3) * e7 + (-1/3) * e8 + (1/3) * e10
  · linear_combination (-1) * e0

/-- Symmetries at `mu = 0`, parametrised by `B` diagonal and `c`. -/
def f0 : ((Fin 3 → ℂ) × ℂ) →ₗ[ℂ] Data where
  toFun p := (Matrix.diagonal fun i => p.2 - 2 * p.1 i, Matrix.diagonal p.1, p.2)
  map_add' p q := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · ext i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    · ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
  map_smul' t p := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · ext i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    · ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]

/-- Symmetries at `mu = 1`: scalar matrices. -/
def f1 : (ℂ × ℂ) →ₗ[ℂ] Data where
  toFun p := (p.1 • 1, p.2 • 1, p.1 + 2 * p.2)
  map_add' p q := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [add_smul]
    · simp [add_smul]
    · simp; ring
  map_smul' t p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [mul_smul]
    · simp [mul_smul]
    · simp; ring

end OMA.S_mo_282398

theorem OMA.solution : type_of% @OMA.S_mo_282398.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro mu hmu x u _ hu h
    obtain ⟨hx, _⟩ := h
    apply hu
    have a := congrFun hx 0
    have b := congrFun hx 1
    have c := congrFun hx 2
    simp [OMA.S_mo_282398.Fx] at a b c
    have prod : (u 0 * u 1 * u 2) ^ 2 * (1 + mu ^ 3) = 0 := by
      have a' : u 0 ^ 2 = -(mu * (u 1 * u 2)) := by linear_combination a
      have b' : u 1 ^ 2 = -(mu * (u 0 * u 2)) := by linear_combination b
      have c' : u 2 ^ 2 = -(mu * (u 0 * u 1)) := by linear_combination c
      have : u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 = -(mu ^ 3 * (u 0 * u 1 * u 2) ^ 2) := by
        rw [a', b', c']; ring
      linear_combination this
    have h1 : (1 : ℂ) + mu ^ 3 ≠ 0 := fun h => hmu (by linear_combination h)
    have h0 : u 0 * u 1 * u 2 = 0 :=
      pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp prod).resolve_right h1)
    have key : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · have h4 : u 1 = 0 := by
            have : u 1 ^ 2 = 0 := by simpa [h3] using b
            exact pow_eq_zero_iff two_ne_zero |>.mp this
          have h5 : u 2 = 0 := by
            have : u 2 ^ 2 = 0 := by simpa [h3] using c
            exact pow_eq_zero_iff two_ne_zero |>.mp this
          exact ⟨h3, h4, h5⟩
        · have h4 : u 0 = 0 := by
            have : u 0 ^ 2 = 0 := by simpa [h3] using a
            exact pow_eq_zero_iff two_ne_zero |>.mp this
          have h5 : u 2 = 0 := by
            have : u 2 ^ 2 = 0 := by simpa [h3] using c
            exact pow_eq_zero_iff two_ne_zero |>.mp this
          exact ⟨h4, h3, h5⟩
      · have h4 : u 0 = 0 := by
          have : u 0 ^ 2 = 0 := by simpa [h2] using a
          exact pow_eq_zero_iff two_ne_zero |>.mp this
        have h5 : u 1 = 0 := by
          have : u 1 ^ 2 = 0 := by simpa [h2] using b
          exact pow_eq_zero_iff two_ne_zero |>.mp this
        exact ⟨h4, h5, h2⟩
    funext i
    fin_cases i
    · exact key.1
    · exact key.2.1
    · exact key.2.2
  · refine ⟨LinearMap.range OMA.S_mo_282398.f0, ?_, ?_⟩
    · rintro ⟨A, B, c⟩
      constructor
      · rintro ⟨⟨b, c'⟩, hp⟩ x u
        rw [← hp]
        simp [OMA.S_mo_282398.f0, OMA.S_mo_282398.D, OMA.S_mo_282398.F, OMA.S_mo_282398.Fx,
          OMA.S_mo_282398.Fu, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
        ring
      · intro h
        have s := OMA.S_mo_282398.sol0 A B c h
        refine ⟨(fun i => B i i, c), ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_282398.f0, s]
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_282398.f0, s]
    · rw [LinearMap.finrank_range_of_inj]
      · simp
      · intro p q h
        have h2 := congrArg (fun z : OMA.S_mo_282398.Data => z.2.1) h
        have h3 := congrArg (fun z : OMA.S_mo_282398.Data => z.2.2) h
        exact Prod.ext (Matrix.diagonal_injective h2) h3
  · refine ⟨LinearMap.range OMA.S_mo_282398.f1, ?_, ?_⟩
    · rintro ⟨A, B, c⟩
      constructor
      · rintro ⟨⟨a, b⟩, hp⟩ x u
        rw [← hp]
        simp [OMA.S_mo_282398.f1, OMA.S_mo_282398.D, OMA.S_mo_282398.F, OMA.S_mo_282398.Fx,
          OMA.S_mo_282398.Fu, Matrix.smul_mulVec, dotProduct, Fin.sum_univ_three]
        ring
      · intro h
        have s := OMA.S_mo_282398.sol1 A B c h
        refine ⟨(A 0 0, B 0 0), ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_282398.f1, s]
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_282398.f1, s]
        · simp [OMA.S_mo_282398.f1, s]
    · rw [LinearMap.finrank_range_of_inj]
      · simp
      · intro p q h
        have h1 := congrArg (fun z : OMA.S_mo_282398.Data => z.1 0 0) h
        have h2 := congrArg (fun z : OMA.S_mo_282398.Data => z.2.1 0 0) h
        simp [OMA.S_mo_282398.f1] at h1 h2
        exact Prod.ext h1 h2
