import OMAStatements.S_mo_306699

namespace OMA.Mo306699Proof

open Matrix OMA.S_mo_306699

variable {ι K : Type} [Fintype ι] [DecidableEq ι]
  [Field K] [LinearOrder K] [IsOrderedRing K]

private theorem weighted_det_pos (A : Matrix ι ι K) (hA : IsP A)
    (a b : ι → K) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, 0 < a i + b i) :
    0 < (diagonal a * A + diagonal b).det := by
  classical
  let D := (detRowAlternating : (ι → K) [⋀^ι]→ₗ[K] K).toMultilinearMap
  let u : ι → ι → K := fun i => a i • A.row i
  let v : ι → ι → K := fun i => b i • (1 : Matrix ι ι K).row i
  have huv : diagonal a * A + diagonal b = Matrix.of (u + v) := by
    ext i j
    rw [← Matrix.mul_one (diagonal b), Matrix.add_apply, diagonal_mul, diagonal_mul]
    rfl
  have hexpand (s : Finset ι) :
      D (s.piecewise u v) =
        (∏ i, if i ∈ s then a i else b i) * principalMinor A s := by
    have hrows : s.piecewise u v =
        fun i => (if i ∈ s then a i else b i) •
          s.piecewise A.row (1 : Matrix ι ι K).row i := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, u, v]
    rw [hrows, D.map_smul_univ, smul_eq_mul]
    congr 1
    exact det_piecewise_one_eq_submatrix_det A s
  rw [huv]
  change 0 < D (u + v)
  rw [D.map_add_univ]
  simp_rw [hexpand]
  apply Finset.sum_pos'
  · intro s _
    exact mul_nonneg (Finset.prod_nonneg fun i _ => by split_ifs; exacts [ha i, hb i])
      (hA s).le
  · let s := Finset.univ.filter (fun i => 0 < a i)
    refine ⟨s, Finset.mem_univ _, mul_pos (Finset.prod_pos fun i _ => ?_) (hA s)⟩
    by_cases hi : 0 < a i
    · simp [s, hi]
    · have hbi : 0 < b i := lt_of_lt_of_le (hab i) (add_le_of_nonpos_left (le_of_not_gt hi))
      simpa [s, hi] using hbi

private theorem det_add_one_pos (A : Matrix ι ι K) (hA : IsP A) : 0 < (A + 1).det := by
  simpa using weighted_det_pos A hA (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => add_pos zero_lt_one zero_lt_one)

omit [LinearOrder K] [IsOrderedRing K] in
private theorem doubled_sq (H : Matrix ι ι K) : (doubled H - 1) ^ 2 = 0 := by
  let U := fromRows H (-H)
  let V : Matrix ι (ι ⊕ ι) K := fromCols 1 1
  have h : V * U = 0 := by simp [V, U, fromCols_mul_fromRows]
  change (1 + U * V - 1) ^ 2 = 0
  rw [add_sub_cancel_left, pow_two, Matrix.mul_assoc U V, ← Matrix.mul_assoc V U,
    h, Matrix.zero_mul, Matrix.mul_zero]

omit [LinearOrder K] [IsOrderedRing K] in
private theorem doubled_charpoly (H : Matrix ι ι K) :
    (doubled H).charpoly = (Polynomial.X - 1) ^ (2 * Fintype.card ι) := by
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) K := fromBlocks 1 0 1 1
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) K := fromBlocks 1 0 (-1) 1
  have hRL : R * L = 1 := by
    simp [R, L, fromBlocks_multiply, fromBlocks_one]
  have hB : doubled H = fromBlocks (1 + H) H (-H) (1 + -H) := by
    rw [doubled, fromRows_mul_fromCols]
    simp only [Matrix.mul_one]
    rw [← fromBlocks_one (l := ι) (m := ι) (α := K), fromBlocks_add]
    simp
  have hT : L * doubled H * R = fromBlocks (1 : Matrix ι ι K) H 0 1 := by
    rw [hB]
    simp [L, R, fromBlocks_multiply]
  calc
    (doubled H).charpoly = (L * doubled H * R).charpoly := by
      rw [charpoly_mul_comm (L * doubled H) R, ← Matrix.mul_assoc, hRL, Matrix.one_mul]
    _ = _ := by
      rw [hT, charpoly_fromBlocks_zero₂₁, charpoly_one, ← pow_add, two_mul]

private def balance (t : Finset (ι ⊕ ι)) (i : ι) : K :=
  (if Sum.inl i ∈ t then 1 else 0) - (if Sum.inr i ∈ t then 1 else 0)

omit [LinearOrder K] [IsOrderedRing K] in
private theorem doubled_minor (H : Matrix ι ι K) (t : Finset (ι ⊕ ι)) :
    principalMinor (doubled H) t = (1 + diagonal (balance t) * H).det := by
  let U := fromRows H (-H)
  let V : Matrix ι (ι ⊕ ι) K := fromCols 1 1
  let f : t → ι ⊕ ι := Subtype.val
  change ((1 + U * V).submatrix f f).det = _
  rw [Matrix.submatrix_add]
  change ((1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K).submatrix f f + (U * V).submatrix f f).det = _
  rw [Matrix.submatrix_one f Subtype.val_injective,
    Matrix.submatrix_mul U V f id f Function.bijective_id, det_one_add_mul_comm]
  apply congrArg (fun M : Matrix ι ι K => (1 + M).det)
  ext i j : 1
  let g : ι ⊕ ι → K := fun x => V i x * U x j
  change (∑ x : t, g x.val) = (diagonal (balance t) * H : Matrix ι ι K) i j
  have ht : Finset.univ.filter (fun x => x ∈ t) = t := by ext x; simp
  rw [← Finset.sum_subtype t (fun _ => Iff.rfl) g]
  conv_lhs => rw [← ht, Finset.sum_filter, Fintype.sum_sum_type]
  have hs (p : ι → Prop) [DecidablePred p] (B : Matrix ι ι K) :
      (∑ x : ι, if p x then (1 : Matrix ι ι K) i x * B x j else 0) =
        if p i then B i j else 0 := by
    have he (x : ι) : (if p x then (1 : Matrix ι ι K) i x * B x j else 0) =
        if i = x then (if p x then B x j else 0) else 0 := by
      by_cases h : i = x <;> by_cases hp : p x <;> simp [Matrix.one_apply, h, hp]
    simp_rw [he, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [g, U, V, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr]
  rw [hs (fun x => Sum.inl x ∈ t) H, hs (fun x => Sum.inr x ∈ t) (-H), diagonal_mul]
  by_cases hl : Sum.inl i ∈ t <;> by_cases hr : Sum.inr i ∈ t <;>
    simp [balance, hl, hr]

omit [IsOrderedRing K] in
private theorem cayley_minor (A : Matrix ι ι K) (hA : 0 < (A + 1).det)
    (t : Finset (ι ⊕ ι)) :
    principalMinor (doubled ((A - 1) * (A + 1)⁻¹)) t * (A + 1).det =
      (diagonal (fun i => 1 + balance t i) * A + diagonal (fun i => 1 - balance t i)).det := by
  have hInv := Matrix.nonsing_inv_mul (A + 1) (isUnit_iff_ne_zero.mpr hA.ne')
  rw [doubled_minor, ← det_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_assoc (diagonal _), Matrix.mul_assoc (A - 1), hInv, Matrix.mul_one]
  congr 1
  ext i j
  simp only [Matrix.add_apply, diagonal_mul, Matrix.sub_apply, diagonal_apply, Matrix.one_apply]
  split_ifs <;> ring

omit [LinearOrder K] [IsOrderedRing K] in
private theorem balance_lift (s : Finset ι) (i : ι) :
    balance (K := K) (liftSet s) i = if i ∈ s then 1 else -1 := by
  by_cases hi : i ∈ s <;> simp [balance, liftSet, Finset.mem_image, hi]

omit [IsOrderedRing K] in
private theorem lifted_minor (A : Matrix ι ι K) (hA : 0 < (A + 1).det) (s : Finset ι) :
    principalMinor (doubled ((A - 1) * (A + 1)⁻¹)) (liftSet s) * (A + 1).det =
      2 ^ Fintype.card ι * principalMinor A s := by
  rw [cayley_minor A hA]
  have h :
      diagonal (fun i => 1 + balance (liftSet s) i) * A +
          diagonal (fun i => 1 - balance (liftSet s) i) =
        (2 : K) • Matrix.of (s.piecewise A.row (1 : Matrix ι ι K).row) := by
    ext i j
    rw [Matrix.add_apply, diagonal_mul, diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    change (1 + balance (liftSet s) i) * A i j +
        (if i = j then 1 - balance (liftSet s) i else 0) =
      2 * s.piecewise A.row (1 : Matrix ι ι K).row i j
    rw [balance_lift]
    by_cases hi : i ∈ s
    · simp only [Finset.piecewise, if_pos hi, sub_self, ite_self, add_zero, Matrix.row]
      ring
    · simp only [Finset.piecewise, if_neg hi, add_neg_cancel, zero_mul, zero_add,
        Matrix.row, Matrix.one_apply]
      split_ifs <;> ring
  rw [h, det_smul, det_piecewise_one_eq_submatrix_det]
  rfl

private theorem cayley_isP (A : Matrix ι ι K) (hA : 0 < (A + 1).det) (hP : IsP A) :
    IsP (doubled ((A - 1) * (A + 1)⁻¹)) := by
  intro t
  have ha (i : ι) : 0 ≤ (1 : K) + balance t i := by
    simp only [balance]
    split_ifs <;> norm_num
  have hb (i : ι) : 0 ≤ (1 : K) - balance t i := by
    simp only [balance]
    split_ifs <;> norm_num
  have hab (i : ι) : 0 < ((1 : K) + balance t i) + (1 - balance t i) := by
    have h : ((1 : K) + balance t i) + (1 - balance t i) = 2 := by ring
    rw [h]
    norm_num
  have hp := weighted_det_pos A hP _ _ ha hb hab
  rw [← cayley_minor A hA t] at hp
  exact pos_of_mul_pos_left hp hA.le

omit [IsOrderedRing K] in
private theorem doubled_one_not_isP [Nonempty ι] :
    ¬ IsP (doubled (1 : Matrix ι ι K)) := by
  intro h
  have hp := h (liftSet (∅ : Finset ι))
  have he : balance (K := K) (liftSet (∅ : Finset ι)) = fun _ => -1 := by
    funext i
    simp [balance_lift]
  rw [doubled_minor, he, ← diagonal_neg, diagonal_one, Matrix.mul_one, add_neg_cancel,
    det_zero] at hp
  exact lt_irrefl _ hp

end OMA.Mo306699Proof

open Matrix OMA.S_mo_306699 OMA.Mo306699Proof in
theorem OMA.solution : type_of% @OMA.S_mo_306699.main := by
  intro K _ _ _ n A
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact doubled_sq _
  · rw [reduction, doubled_charpoly, Fintype.card_fin]
  · by_cases h : 0 < (A + 1).det
    · rw [reduction, if_pos h]
      refine ⟨fun hP s => ?_, cayley_isP A h⟩
      have hp := mul_pos (hP (liftSet s)) h
      rw [lifted_minor A h s] at hp
      exact pos_of_mul_pos_right hp (pow_nonneg (by norm_num) _)
    · rw [reduction, if_neg h]
      have hn : n ≠ 0 := by
        intro hn
        subst n
        apply h
        rw [det_isEmpty]
        exact zero_lt_one
      let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      exact ⟨fun hp => (doubled_one_not_isP hp).elim, fun hp => (h (det_add_one_pos A hp)).elim⟩
  · intro h s
    rw [reduction, if_pos h]
    simpa only [Fintype.card_fin] using lifted_minor A h s
