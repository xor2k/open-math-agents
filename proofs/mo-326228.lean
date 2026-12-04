import OMAStatements.S_mo_326228

open OMA.S_mo_326228

lemma oma326228_curve_deriv (A V : Fin 2 → Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => A + t • V) V 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const V).const_add A)

lemma oma326228_deriv_entry
    (q : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ))
    (A V : Fin 2 → Fin 2 → ℝ)
    (L : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℝ))
    (hq : HasFDerivAt q L A) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => q (A + t • V) i j) (L V i j) 0 := by
  let e : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i)
  have hc : HasDerivAt (fun t : ℝ => q (A + t • V)) (L V) 0 := by
    have hq' : HasFDerivAt q L (A + (0 : ℝ) • V) := by simpa using hq
    exact hq'.comp_hasDerivAt (0 : ℝ) (oma326228_curve_deriv A V)
  exact e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc

theorem OMA.solution : type_of% @OMA.S_mo_326228.main := by
  classical
  intro h
  obtain ⟨q, hq⟩ := h 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 2, 0]
  let B (t : ℝ) : Fin 2 → Fin 2 → ℝ := A + t • V
  let M (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := B t
  let Q : Matrix (Fin 2) (Fin 2) ℝ := q A
  have hB (t : ℝ) : M t = !![1, 0; 2 * t, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, B, A, V, mul_comm]
  have hBdet (t : ℝ) : (M t).det ≠ 0 := by
    rw [hB, Matrix.det_fin_two]
    norm_num
  have hAdet : A.det ≠ 0 := by
    norm_num [A, Matrix.det_fin_two]
  have hVH : A * H = V := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, H, V, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨horth, _, hpos, _, L, hder, himage⟩ := hq A hAdet
  have hzero (t : ℝ) : q (B t) 0 1 = -(2 * t) * q (B t) 1 1 := by
    have hz := (hq (B t) (hBdet t)).2.1 1 0 (by decide)
    let P : Matrix (Fin 2) (Fin 2) ℝ := q (B t)
    change (P.transpose * M t) 1 0 = 0 at hz
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hz
    change q (B t) 0 1 * M t 0 0 + q (B t) 1 1 * M t 1 0 = 0 at hz
    rw [hB t] at hz
    change q (B t) 0 1 * 1 + q (B t) 1 1 * (2 * t) = 0 at hz
    linarith
  have h01 : q A 0 1 = 0 := by simpa [B] using hzero 0
  have h11sq : (q A 1 1) ^ 2 = 1 := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) horth
    change (Q.transpose * Q) 1 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 at he
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at he
    change q A 0 1 * q A 0 1 + q A 1 1 * q A 1 1 = 1 at he
    simpa only [h01, zero_mul, zero_add, pow_two] using he
  have h11pos : 0 < 2 * q A 1 1 := by
    have hp := hpos 1
    change 0 < (Q.transpose * A) 1 1 at hp
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hp
    change 0 < q A 0 1 * 0 + q A 1 1 * 2 at hp
    linarith
  have h11 : q A 1 1 = 1 := by
    nlinarith
  have h00sq : (q A 0 0) ^ 2 = 1 := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) horth
    have hf := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) horth
    have h10 : q A 1 0 = 0 := by
      change (Q.transpose * Q) 0 1 =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 at hf
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hf
      have hOne : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 :=
        Matrix.one_apply_ne (by decide)
      rw [hOne] at hf
      change q A 0 0 * q A 0 1 + q A 1 0 * q A 1 1 = 0 at hf
      simpa only [h01, h11, mul_zero, mul_one, zero_add] using hf
    change (Q.transpose * Q) 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at he
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at he
    change q A 0 0 * q A 0 0 + q A 1 0 * q A 1 0 = 1 at he
    simpa only [h10, zero_mul, add_zero, pow_two] using he
  have hd01 := oma326228_deriv_entry q A V L hder 0 1
  have hd11 : HasDerivAt (fun t : ℝ => q (B t) 1 1) (L V 1 1) 0 :=
    oma326228_deriv_entry q A V L hder 1 1
  have ht : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).neg) using 1 <;>
      first | rfl | norm_num
  have hfun : (fun t : ℝ => -(2 * t) * q (B t) 1 1) =
      (fun t : ℝ => q (B t) 0 1) := by
    funext t
    exact (hzero t).symm
  have hp : HasDerivAt (fun t : ℝ => -(2 * t) * q (B t) 1 1)
      ((-2) * q (B 0) 1 1 + (-(2 * (0 : ℝ))) * L V 1 1) 0 := ht.mul hd11
  rw [hfun] at hp
  have hb0 : B 0 = (show Fin 2 → Fin 2 → ℝ from A) := by
    simp [B]
    rfl
  have hp' : HasDerivAt (fun t : ℝ => q (B t) 0 1) (-2) 0 := by
    simpa only [hb0, h11, mul_one, mul_zero, neg_zero, zero_mul, add_zero] using hp
  have hD : L V 0 1 = -2 := hd01.unique hp'
  have hH : (∑ i, ∑ j, (H i j) ^ 2) ≤ 1 := by
    norm_num [H, Fin.sum_univ_two]
  have hLV := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℝ => L T) hVH
  have hm := (Set.ext_iff.mp himage (L V)).mp ⟨H, hH, hLV⟩
  obtain ⟨K, hK, hEq⟩ := hm
  rcases hK with ⟨hK, _⟩
  have hK01 : (K 0 1) ^ 2 ≤ 1 := by
    change (∑ i, ∑ j, (K i j) ^ 2) ≤ 1 at hK
    simp only [Fin.sum_univ_two] at hK
    nlinarith [sq_nonneg (K 0 0), sq_nonneg (K 1 0), sq_nonneg (K 1 1)]
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hEq
  have hm01 : q A 0 0 * K 0 1 = -2 := by
    change (Q * K) 0 1 = L V 0 1 at he
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at he
    change q A 0 0 * K 0 1 + q A 0 1 * K 1 1 = L V 0 1 at he
    simpa only [h01, hD, zero_mul, add_zero] using he
  have hs := congrArg (fun r : ℝ => r ^ 2) hm01
  change (q A 0 0 * K 0 1) ^ 2 = (-2 : ℝ) ^ 2 at hs
  rw [mul_pow, h00sq, one_mul] at hs
  norm_num at hs
  linarith
