import OMAStatements.S_mo_218699

open OMA.S_mo_218699
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]
  have hQ (a : ℝ) :
      Q *ᵥ (fun _ => a) = fun _ => (1 / 2 : ℝ) * a := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · change 0 * a + (1 / 2 : ℝ) * a = (1 / 2 : ℝ) * a
      simp
    · change (1 / 2 : ℝ) * a + 0 * a = (1 / 2 : ℝ) * a
      simp
  have h (k : ℕ) :
      (Q ^ k) *ᵥ (fun _ => 1) = fun _ => (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ' Q, pow_succ' (1 / 2 : ℝ)]
        calc
          _ = Q *ᵥ ((Q ^ k) *ᵥ (fun _ => 1)) := by
            first
            | exact (Matrix.mulVec_mulVec _ _ _).symm
            | exact Matrix.mulVec_mulVec _ _ _
            | symm
              exact?
          _ = _ := by rw [ih, hQ]
  constructor
  · intro k
    change (Q ^ k) *ᵥ (fun _ => 1) = (1 / 2 : ℝ) ^ k • (fun _ => 1)
    funext i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using congrFun (h k) i
  · intro k
    rw [pow_succ]
    ring
