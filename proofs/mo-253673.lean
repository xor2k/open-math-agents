import OMAStatements.S_mo_253673

open OMA.S_mo_253673
open scoped Matrix

private lemma det_fromBlocks_skew_diag (m : ℕ) (B : Matrix (Fin m) (Fin m) ℤ) :
    (Matrix.fromBlocks 0 B (-B) 0).det = B.det ^ 2 := by
  let M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := Matrix.fromBlocks 0 B (-B) 0
  let N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := Matrix.fromBlocks B 0 0 (-B)
  have hMN : M = Matrix.submatrix N id (Equiv.sumComm (Fin m) (Fin m)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [M, N, Matrix.fromBlocks]
  have hdetN : N.det = (-1 : ℤ) ^ m * B.det ^ 2 := by
    unfold N
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Fintype.card_fin]
    ring
  have hsign : (Equiv.Perm.sign (Equiv.sumComm (Fin m) (Fin m)) : ℤ) = (-1 : ℤ) ^ m := by
    let sw (i : Fin m) : Equiv.Perm (Fin m ⊕ Fin m) := Equiv.swap (Sum.inl i) (Sum.inr i)
    have hfold : ∀ (l : List (Fin m)), l.Nodup →
        ((l.map sw).prod : Fin m ⊕ Fin m → Fin m ⊕ Fin m) = fun x =>
          match x with
          | Sum.inl i => if i ∈ l then Sum.inr i else Sum.inl i
          | Sum.inr i => if i ∈ l then Sum.inl i else Sum.inr i := by
      intro l hnd
      induction l with
      | nil =>
        funext x; rcases x with i | i <;> rfl
      | cons a t ih =>
        have hat : a ∉ t := (List.nodup_cons.mp hnd).1
        have hnt : t.Nodup := (List.nodup_cons.mp hnd).2
        simp only [List.map_cons, List.prod_cons]
        funext x
        change sw a ((t.map sw).prod x) = _
        rw [ih hnt]
        rcases x with i | i
        · by_cases hi : i = a
          · subst hi; simp [sw, hat]
          · by_cases hit : i ∈ t <;> simp [sw, hi, hit, Equiv.swap_apply_of_ne_of_ne]
        · by_cases hi : i = a
          · subst hi; simp [sw, hat]
          · by_cases hit : i ∈ t <;> simp [sw, hi, hit, Equiv.swap_apply_of_ne_of_ne]
    let l : List (Fin m) := List.finRange m
    have heq : (Equiv.sumComm (Fin m) (Fin m) : Equiv.Perm (Fin m ⊕ Fin m)) =
        (l.map sw).prod := by
      ext x
      have := congrFun (hfold l (List.nodup_finRange m)) x
      rcases x with i | i <;> simpa [l, Equiv.sumComm, List.mem_finRange] using this.symm
    have hslist : ∀ (ks : List (Fin m)),
        ((Equiv.Perm.sign (ks.map sw).prod) : ℤ) = (-1 : ℤ) ^ ks.length := by
      intro ks
      induction ks with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, Units.val_mul,
          pow_succ]
        rw [ih, show (Equiv.Perm.sign (sw a) : ℤ) = -1 by
          simp [sw, Equiv.Perm.sign_swap (by simp : (Sum.inl a : Fin m ⊕ Fin m) ≠ Sum.inr a)]]
        ring
    rw [heq, hslist l]
    simp [l]
  have hdetM : M.det = (Equiv.Perm.sign (Equiv.sumComm (Fin m) (Fin m)) : ℤ) * N.det := by
    rw [hMN, Matrix.det_permute' (Equiv.sumComm (Fin m) (Fin m)) N]
    simp
  rw [hdetM, hdetN, hsign]
  have hsq : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
    rw [← pow_add, show m + m = 2 * m by omega, pow_mul]
    simp
  calc (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * B.det ^ 2)
      = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * B.det ^ 2 := by ring
    _ = B.det ^ 2 := by rw [hsq, one_mul]

private lemma J_transpose (n : ℕ) : (J n)ᵀ = -J n := by
  unfold J
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

private lemma J_det (n : ℕ) : (J n).det = 1 := by
  unfold J
  rw [det_fromBlocks_skew_diag, Matrix.det_one]
  norm_num

private lemma skew_det_fin1 (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ)
    (hS : Sᵀ = -S) :
    S.det = (S (Sum.inl 0) (Sum.inr 0)) ^ 2 := by
  have h00 : S (Sum.inl 0) (Sum.inl 0) = 0 := by
    have := congrFun (congrFun hS (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    omega
  have h11 : S (Sum.inr 0) (Sum.inr 0) = 0 := by
    have := congrFun (congrFun hS (Sum.inr 0)) (Sum.inr 0)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    omega
  have h10 : S (Sum.inr 0) (Sum.inl 0) = -S (Sum.inl 0) (Sum.inr 0) := by
    have := congrFun (congrFun hS (Sum.inl 0)) (Sum.inr 0)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    linarith
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    { toFun := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
      invFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
  rw [← Matrix.det_reindex_self e.symm S, Matrix.det_fin_two]
  simp [e, h00, h11, h10, sq]

theorem OMA.solution : type_of% @OMA.S_mo_253673.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨J_transpose n, J_det n⟩
  · intro m g P
    have hskew : (inducedForm P)ᵀ = -inducedForm P := by
      unfold inducedForm
      simp [Matrix.transpose_mul, J_transpose, Matrix.mul_assoc]
    have hdet : (compMap P).det = (inducedForm P).det := by
      unfold compMap
      rw [Matrix.det_mul, Matrix.det_transpose, J_det, mul_one]
    exact ⟨hskew, hdet⟩
  · intro g P
    unfold compMap inducedForm
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Matrix.det_transpose, J_det]
    ring
  · intro g P
    have hskew : (inducedForm P)ᵀ = -inducedForm P := by
      unfold inducedForm
      simp [Matrix.transpose_mul, J_transpose, Matrix.mul_assoc]
    have hdet : (compMap P).det = (inducedForm P).det := by
      unfold compMap
      rw [Matrix.det_mul, Matrix.det_transpose, J_det, mul_one]
    rw [hdet]
    exact skew_det_fin1 (inducedForm P) hskew
  · intro m d
    rw [det_fromBlocks_skew_diag, Matrix.det_diagonal]
