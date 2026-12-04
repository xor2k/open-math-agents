import OMAStatements.S_mo_331142

open OMA.S_mo_331142
open Matrix
open scoped MatrixGroups

def oma331142BlockHom (k : Type) [Field k] : SL(2, k) →* SL(3, k) where
  toFun := block
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block]
  map_mul' A B := by
    apply Subtype.ext
    change (↑(block (A * B)) : Matrix (Fin 3) (Fin 3) k) =
      (↑(block A) : Matrix (Fin 3) (Fin 3) k) * (↑(block B) : Matrix (Fin 3) (Fin 3) k)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, Matrix.mul_apply, Fin.sum_univ_succ]

def oma331142RootHom (k : Type) [Field k] : Multiplicative k →* SL(3, k) where
  toFun x := root x.toAdd
  map_one' := by
    change root (0 : k) = 1
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [root]
  map_mul' x y := by
    change root (x.toAdd + y.toAdd) = root x.toAdd * root y.toAdd
    apply Subtype.ext
    change (↑(root (x.toAdd + y.toAdd)) : Matrix (Fin 3) (Fin 3) k) =
      (↑(root x.toAdd) : Matrix (Fin 3) (Fin 3) k) * (↑(root y.toAdd) : Matrix (Fin 3) (Fin 3) k)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [root, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  refine ⟨oma331142BlockHom k, oma331142RootHom k, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro A B h
    change block A = block B at h
    apply Subtype.ext
    ext i j
    have entry (p q : Fin 3) := congrArg (fun C : SL(3, k) => (C : Matrix (Fin 3) (Fin 3) k) p q) h
    fin_cases i <;> fin_cases j
    · exact entry 0 0
    · exact entry 0 2
    · exact entry 2 0
    · exact entry 2 2
  · intro x y h
    change root x.toAdd = root y.toAdd at h
    exact congrArg (fun C : SL(3, k) => (C : Matrix (Fin 3) (Fin 3) k) 0 2) h
  · intro M
    change ((∃ A, block A = M) ∧ (∃ B, upper k * block B * (upper k)⁻¹ = M)) ↔
      ∃ x : Multiplicative k, root x.toAdd = M
    constructor
    · rintro ⟨⟨A, rfl⟩, ⟨B, h⟩⟩
      have hh : block A * upper k = upper k * block B := by
        calc
          block A * upper k = (upper k * block B * (upper k)⁻¹) * upper k :=
            congrArg (fun C : SL(3, k) => C * upper k) h.symm
          _ = upper k * block B := by simp [mul_assoc]
      have entry (p q : Fin 3) :
          ((block A : Matrix (Fin 3) (Fin 3) k) * (upper k : Matrix (Fin 3) (Fin 3) k)) p q =
          ((upper k : Matrix (Fin 3) (Fin 3) k) * (block B : Matrix (Fin 3) (Fin 3) k)) p q :=
        congrArg (fun C : SL(3, k) => (C : Matrix (Fin 3) (Fin 3) k) p q) hh
      have ha : A 0 0 = 1 := by
        simpa [block, upper, Matrix.mul_apply, Fin.sum_univ_succ] using entry 0 1
      have hc : A 1 0 = 0 := by
        simpa [block, upper, Matrix.mul_apply, Fin.sum_univ_succ] using entry 2 1
      have hd' : B 1 1 = 1 := by
        simpa [block, upper, Matrix.mul_apply, Fin.sum_univ_succ] using (entry 1 2).symm
      have hd : A 1 1 = 1 := by
        simpa [block, upper, Matrix.mul_apply, Fin.sum_univ_succ, hd'] using entry 2 2
      refine ⟨Multiplicative.ofAdd (A 0 1), ?_⟩
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [block, root, ha, hc, hd]
    · rintro ⟨x, rfl⟩
      let A : SL(2, k) := ⟨!![1, x.toAdd; 0, 1], by simp [Matrix.det_fin_two]⟩
      have hA : block A = root x.toAdd := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, block, root]
      refine ⟨⟨A, hA⟩, ⟨A, ?_⟩⟩
      rw [hA]
      have hcomm : upper k * root x.toAdd = root x.toAdd * upper k := by
        apply Subtype.ext
        change (↑(upper k) : Matrix (Fin 3) (Fin 3) k) * (↑(root x.toAdd) : Matrix (Fin 3) (Fin 3) k) =
          (↑(root x.toAdd) : Matrix (Fin 3) (Fin 3) k) * (↑(upper k) : Matrix (Fin 3) (Fin 3) k)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [upper, root, Matrix.mul_apply, Fin.sum_univ_succ]
      rw [hcomm, mul_assoc]
      simp
