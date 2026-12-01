import OMAStatements.S_mo_53534

open OMA.S_mo_53534

theorem OMA.solution : type_of% @OMA.S_mo_53534.main := by
  intro coincide
  let s : W := Equiv.swap 0 1
  have hs : s ≠ 1 := by
    intro h
    have h₀ := congrArg (fun w : W => w (0 : Fin 2)) h
    change (1 : Fin 2) = 0 at h₀
    exact (by decide : (1 : Fin 2) ≠ 0) h₀
  have hKL : KL s 1 := by
    intro S I stable he
    let v : R := AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)
    have hC : v • C 1 + Tmul (C 1) = C s := by
      simp [v, C, hs, Tmul, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [← hC]
    exact I.add_mem (I.smul_mem v he) (stable _ he)
  let E : M := Matrix.single 0 1 1
  have hE : strict E := by
    intro i j hji
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) hji
  have he : sat 1 E := by
    refine ⟨1, 1, E, ?_, by simp, by simp, hE, hE, by simp⟩
    intro i j hji
    exact Matrix.one_apply_ne (ne_of_gt hji)
  obtain ⟨g, h, N, _, _, _, hN, hsN, hEq⟩ := (coincide s 1).mp hKL E he
  have hN01 : N 0 1 = 0 := by
    simpa [s] using hsN 1 0 (by decide)
  have hzero : N = 0 := by
    ext i j
    change N i j = 0
    fin_cases i <;> fin_cases j <;> first | exact hN _ _ (by decide) | exact hN01
  have hEzero : E = 0 := by simpa [hzero] using hEq
  have h01 := congrArg (fun A : M => A (0 : Fin 2) (1 : Fin 2)) hEzero
  simp [E] at h01
