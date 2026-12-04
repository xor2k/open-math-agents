import OMAStatements.S_mo_452651
import Mathlib

open OMA.S_mo_452651

private def directions : Fin 13 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, -1, 1], ![1, 0, 1],
    ![-1, 0, 1], ![1, 1, 0], ![-1, 1, 0], ![1, 1, 1], ![1, -1, 1], ![-1, 1, 1],
    ![-1, -1, 1]]

private lemma dot_three (x y : Fin 3 → ℝ) :
    x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma scale_dot (r s : ℝ) (x y : Fin 3 → ℝ) :
    (r • x) ⬝ᵥ (s • y) = r * s * (x ⬝ᵥ y) := by
  simp only [dot_three, Pi.smul_apply, smul_eq_mul]
  ring

private lemma unit_normalized (x : Fin 3 → ℝ) (hx : 0 < x ⬝ᵥ x) :
    let r := (Real.sqrt (x ⬝ᵥ x))⁻¹
    (r • x) ⬝ᵥ (r • x) = 1 := by
  dsimp only
  let t := Real.sqrt (x ⬝ᵥ x)
  have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx)
  have hsq : t ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hx.le
  change (t⁻¹ • x) ⬝ᵥ (t⁻¹ • x) = 1
  rw [scale_dot, ← hsq]
  field_simp [ht]

private lemma orthogonal_bound (x y a : Fin 3 → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (ha : a ⬝ᵥ a = 1)
    (hxy : x ⬝ᵥ y = 0) : (x ⬝ᵥ a) ^ 2 + (y ⬝ᵥ a) ^ 2 ≤ 1 := by
  let u := x ⬝ᵥ a
  let v := y ⬝ᵥ a
  have hu : x 0 * a 0 + x 1 * a 1 + x 2 * a 2 = u := (dot_three x a).symm
  have hv : y 0 * a 0 + y 1 * a 1 + y 2 * a 2 = v := (dot_three y a).symm
  have hres :
      (a 0 - u * x 0 - v * y 0) ^ 2 + (a 1 - u * x 1 - v * y 1) ^ 2 +
        (a 2 - u * x 2 - v * y 2) ^ 2 = 1 - u ^ 2 - v ^ 2 := by
    simp only [dot_three] at hx hy ha hxy
    linear_combination ha + u ^ 2 * hx + v ^ 2 * hy + 2 * u * v * hxy -
      2 * u * hu - 2 * v * hv
  have hnon := add_nonneg
    (add_nonneg (sq_nonneg (a 0 - u * x 0 - v * y 0)) (sq_nonneg (a 1 - u * x 1 - v * y 1)))
    (sq_nonneg (a 2 - u * x 2 - v * y 2))
  rw [hres] at hnon
  change u ^ 2 + v ^ 2 ≤ 1
  linarith

private lemma cap_square (t : ℝ) (h : 1 / Real.sqrt 2 < |t|) : 1 / 2 < t ^ 2 := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hp := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos (abs_nonneg t) hpos)
  nlinarith only [hp, hsq, sq_abs t]

private lemma three_colors :
    ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w = x ∨ w = y ∨ w = z := by
  decide

private lemma paired_colors :
    ∀ x y z a b : Fin 3, x ≠ z → y ≠ z → x ≠ y → z ≠ a → z ≠ b → a ≠ b →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  decide

private lemma fin_literal (n k : ℕ) [NeZero n] :
    (OfNat.ofNat k : Fin n) = ⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩ := rfl

private lemma vec_cons_mk {α : Type*} {n : ℕ} (a : α) (v : Fin n → α)
    (k : ℕ) (hk : k < n + 1) :
    Matrix.vecCons a v ⟨k, hk⟩ =
      if h : k = 0 then a else v ⟨k - 1, by omega⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [dif_neg (Nat.succ_ne_zero _)]
    rfl

private lemma no_coloring (c : Fin 13 → Fin 3)
    (h : ∀ i j, directions i ⬝ᵥ directions j = 0 → c i ≠ c j) : False := by
  obtain ⟨e0_1, e0_2, e1_2,
      e0_3, e0_4, e3_4,
      e1_5, e1_6, e5_6,
      e2_7, e2_8, e7_8,
      e9_4, e9_6, e9_8,
      e10_3, e10_6, e10_7,
      e11_4, e11_5, e11_7,
      e12_3, e12_5, e12_8⟩ :
      c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2 ∧
      c 0 ≠ c 3 ∧ c 0 ≠ c 4 ∧ c 3 ≠ c 4 ∧
      c 1 ≠ c 5 ∧ c 1 ≠ c 6 ∧ c 5 ≠ c 6 ∧
      c 2 ≠ c 7 ∧ c 2 ≠ c 8 ∧ c 7 ≠ c 8 ∧
      c 9 ≠ c 4 ∧ c 9 ≠ c 6 ∧ c 9 ≠ c 8 ∧
      c 10 ≠ c 3 ∧ c 10 ≠ c 6 ∧ c 10 ≠ c 7 ∧
      c 11 ≠ c 4 ∧ c 11 ≠ c 5 ∧ c 11 ≠ c 7 ∧
      c 12 ≠ c 3 ∧ c 12 ≠ c 5 ∧ c 12 ≠ c 8 := by
    refine ⟨h _ _ ?_, h _ _ ?_, h _ _ ?_,
      h _ _ ?_, h _ _ ?_, h _ _ ?_,
      h _ _ ?_, h _ _ ?_, h _ _ ?_,
      h _ _ ?_, h _ _ ?_, h _ _ ?_,
      h _ _ ?_, h _ _ ?_, h _ _ ?_,
      h _ _ ?_, h _ _ ?_, h _ _ ?_,
      h _ _ ?_, h _ _ ?_, h _ _ ?_,
      h _ _ ?_, h _ _ ?_, h _ _ ?_⟩ <;>
      simp only [directions, dot_three, fin_literal, vec_cons_mk, Nat.reduceMod, Nat.reduceSub,
        Nat.reduceEqDiff, dite_false, dite_true] <;> norm_num
  have p := paired_colors _ _ _ _ _ e0_3.symm e0_4.symm e3_4 e0_1 e0_2 e1_2
  have q := paired_colors _ _ _ _ _ e1_5.symm e1_6.symm e5_6 e0_1.symm e1_2 e0_2
  have r := paired_colors _ _ _ _ _ e2_7.symm e2_8.symm e7_8 e0_2.symm e1_2.symm e0_1
  have blocked (i : Fin 13) (h0 : c i ≠ c 0) (h1 : c i ≠ c 1) (h2 : c i ≠ c 2) : False :=
    (three_colors _ _ _ _ e0_1 e0_2 e1_2).elim h0 (fun heq => heq.elim h1 h2)
  rcases p with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases q with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases r with ⟨h7, h8⟩ | ⟨h7, h8⟩
  · exact blocked 10 (h7 ▸ e10_7) (h3 ▸ e10_3) (h6 ▸ e10_6)
  · exact blocked 11 (h5 ▸ e11_5) (h7 ▸ e11_7) (h4 ▸ e11_4)
  · exact blocked 9 (h6 ▸ e9_6) (h8 ▸ e9_8) (h4 ▸ e9_4)
  · exact blocked 12 (h8 ▸ e12_8) (h3 ▸ e12_3) (h5 ▸ e12_5)
  · exact blocked 12 (h5 ▸ e12_5) (h8 ▸ e12_8) (h3 ▸ e12_3)
  · exact blocked 9 (h8 ▸ e9_8) (h4 ▸ e9_4) (h6 ▸ e9_6)
  · exact blocked 11 (h7 ▸ e11_7) (h4 ▸ e11_4) (h5 ▸ e11_5)
  · exact blocked 10 (h6 ▸ e10_6) (h7 ▸ e10_7) (h3 ▸ e10_3)

theorem OMA.solution : type_of% @OMA.S_mo_452651.main := by
  classical
  intro P hP a ha
  change P = directions at hP
  subst P
  by_contra! h
  choose c hc using h
  have hnorm (i : Fin 13) : 0 < directions i ⬝ᵥ directions i := by
    fin_cases i <;>
      simp only [directions, dot_three, fin_literal, vec_cons_mk, Nat.reduceMod, Nat.reduceSub,
        Nat.reduceEqDiff, dite_false, dite_true] <;> norm_num
  let x (i : Fin 13) := (Real.sqrt (directions i ⬝ᵥ directions i))⁻¹ • directions i
  have hx (i : Fin 13) : x i ⬝ᵥ x i = 1 := unit_normalized _ (hnorm i)
  apply no_coloring c
  intro i j hij hsame
  have horth : x i ⬝ᵥ x j = 0 := by
    dsimp only [x]
    rw [scale_dot, hij, mul_zero]
  have hi : 1 / 2 < (x i ⬝ᵥ a (c i)) ^ 2 := cap_square _ (hc i)
  have hj : 1 / 2 < (x j ⬝ᵥ a (c i)) ^ 2 := by
    rw [hsame]
    exact cap_square _ (hc j)
  have hb := orthogonal_bound (x i) (x j) (a (c i)) (hx i) (hx j) (ha (c i)) horth
  linarith only [hi, hj, hb]
