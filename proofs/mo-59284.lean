import OMAStatements.S_mo_59284

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_59284.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ s n x g hx hnil hg
    set v : Fin (n+1) → K := fun i => g i 0 with hv
    have hgs : IsUnit (g.map s).det := by
      have h : (g.map s).det = s g.det := (s.map_det g).symm
      rw [h]; exact hg.map s
    have hcol : ∀ i, ((g.map s)⁻¹ * x * g) i 0 = ((g.map s)⁻¹ *ᵥ (x *ᵥ v)) i := by
      intro i
      rw [mulVec_mulVec]
      rfl
    constructor
    · intro h
      set c := ((g.map s)⁻¹ * x * g) 0 0 with hc
      have h1 : (g.map s)⁻¹ *ᵥ (x *ᵥ v) = Pi.single 0 c := by
        funext i
        rw [← hcol]
        by_cases hi : i = 0
        · subst hi; simp [hc]
        · rw [h i hi, Pi.single_eq_of_ne hi]
      have h2 : x *ᵥ v = c • (s ∘ v) := by
        have := congrArg ((g.map s) *ᵥ ·) h1
        simp only [mulVec_mulVec] at this
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hgs, Matrix.one_mul] at this
        rw [this]
        funext i
        simp [mulVec_single, hv, mul_comm]
      have hv0 : v ≠ 0 := by
        intro h0
        have : g.det = 0 := det_eq_zero_of_column_eq_zero 0 (fun i => congrFun h0 i)
        rw [this] at hg
        exact not_isUnit_zero hg
      have hinj : Function.Injective s := s.injective
      have hsx : ∀ k : ℕ, x *ᵥ (s^[k] ∘ v) = (s^[k] c) • (s^[k+1] ∘ v) := by
        intro k
        induction k with
        | zero => simpa using h2
        | succ k ih =>
          funext i
          have e := RingHom.map_mulVec s x (s^[k] ∘ v) i
          rw [hx, ih] at e
          have w : s ∘ (s^[k] ∘ v) = s^[k+1] ∘ v := by
            funext l
            simp only [Function.comp_apply, Function.iterate_succ_apply']
          rw [w] at e
          rw [← e]
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, Function.comp_apply, Function.iterate_succ_apply']
      have hiter : ∀ m : ℕ, ∃ d : K, (c ≠ 0 → d ≠ 0) ∧ (x ^ m) *ᵥ v = d • (s^[m] ∘ v) := by
        intro m
        induction m with
        | zero => exact ⟨1, fun _ => one_ne_zero, by simp⟩
        | succ m ih =>
          obtain ⟨d, hd, he⟩ := ih
          refine ⟨d * s^[m] c, fun h => mul_ne_zero (hd h) ?_, ?_⟩
          · intro h0
            exact h ((hinj.iterate m) (by rw [h0, iterate_map_zero]))
          · rw [pow_succ', ← mulVec_mulVec, he, mulVec_smul, hsx, smul_smul]
      have hc0 : c = 0 := by
        by_contra hc0
        obtain ⟨m, hm⟩ := hnil
        obtain ⟨d, hd, he⟩ := hiter m
        rw [hm, zero_mulVec] at he
        have hne : (s^[m] ∘ v) ≠ 0 := by
          intro h0
          apply hv0
          funext i
          have := congrFun h0 i
          exact (hinj.iterate m) (by simpa [iterate_map_zero] using this)
        exact (smul_ne_zero (hd hc0) hne) he.symm
      rw [h2, hc0, zero_smul]
    · intro h i _
      rw [hcol, h, mulVec_zero]
      rfl
  · intro R _ q t
    have hi : (!![1, 0; t ^ q, 1] : Matrix (Fin 2) (Fin 2) R)⁻¹ = !![1, 0; -t ^ q, 1] := by
      apply inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    rw [hi]
    have e : (!![1, 0; -t ^ q, 1] * !![0, 1; 0, 0] * !![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) R) 1 0
        = -(t ^ (q+1)) := by
      simp [mul_apply, Fin.sum_univ_two, pow_succ]
    rw [e, neg_eq_zero]
  · intro R _ _ q t
    have hi : (!![t ^ q, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R)⁻¹ = !![0, 1; -1, t ^ q] := by
      apply inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    rw [hi]
    have e : (!![0, 1; -1, t ^ q] * !![0, 1; 0, 0] * !![t, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R) 1 0
        = -1 := by
      simp [mul_apply, Fin.sum_univ_two]
    rw [e]
    exact neg_ne_zero.2 one_ne_zero
