import OMAStatements.S_mo_270403
import Mathlib

open OMA.S_mo_270403

theorem OMA.solution : type_of% @OMA.S_mo_270403.main := by
  let Lf : Coord 2 →ₗ[ℝ] Coord 3 :=
    { toFun := fun x => ![x 0, x 1, 0]
      map_add' := by
        intro x y; funext i; fin_cases i <;> simp
      map_smul' := by
        intro c x; funext i; fin_cases i <;> simp }
  refine ⟨fun t => ![t 0, t 1, 0], LinearMap.toContinuousLinearMap Lf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Continuous.isClosedEmbedding
    · refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> first | exact continuous_const | (constructor <;> fun_prop)
    · intro a b h
      funext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
  · apply Continuous.isClosedEmbedding
    · refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
      fin_cases i <;> simp <;> first | exact continuous_const | (constructor <;> fun_prop)
    · intro a b h
      have h' := congrArg Prod.fst h
      funext i
      fin_cases i
      · exact congrFun h' 0
      · exact congrFun h' 1
  · intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Lf] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · intro x
    funext i
    fin_cases i <;> simp [Lf, quotientPoint] <;> rfl
  · have hv : volume metric (fun i => (LinearMap.toContinuousLinearMap Lf) (positiveFrame i)) = 1 := by
      unfold volume
      rw [Real.sqrt_eq_one, ← Matrix.det_one (n := Fin 4) (R := ℝ)]
      congr 1
      funext j k
      fin_cases j <;> fin_cases k <;> simp [metric, Lf, positiveFrame, Fin.sum_univ_succ]
    rw [hv]
    simp [wedgeHalfSquare, kahler, Lf, positiveFrame, Fin.sum_univ_succ]
  · have hv : volume (fun (u v : Coord 3 × Coord 1) => metric u.1 v.1 + metric u.2 v.2)
        (fun i => ((LinearMap.toContinuousLinearMap Lf) (positiveFrame i), 0)) = 1 := by
      unfold volume
      rw [Real.sqrt_eq_one, ← Matrix.det_one (n := Fin 4) (R := ℝ)]
      congr 1
      funext j k
      fin_cases j <;> fin_cases k <;> simp [metric, Lf, positiveFrame, Fin.sum_univ_succ]
    rw [hv]
    have hd : (Matrix.det (fun j k : Fin 4 =>
      let z := Fin.append ((LinearMap.toContinuousLinearMap Lf) (positiveFrame j)) (0 : Coord 1) k
      Complex.mk z.1 z.2)) = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero 3
      intro j
      fin_cases j <;> simp [Lf, positiveFrame, Fin.append, Fin.addCases] <;> rfl
    unfold cayley
    simp only [Prod.snd_zero, Prod.fst_zero] at hd ⊢
    rw [hd]
    simp [wedgeHalfSquare, kahler, Lf, positiveFrame, Fin.sum_univ_succ]
