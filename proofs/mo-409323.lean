import OMAStatements.S_mo_409323
import Mathlib

namespace OMA.P_mo_409323

open OMA.S_mo_409323

lemma deriv2_log (k x y : ℝ) :
    deriv (fun s => deriv (fun t => logHk k t y) s) x =
      -2 * k * (1 - x ^ 2 + y ^ 2) / (1 + x ^ 2 + y ^ 2) ^ 2 := by
  have hd1 : ∀ s : ℝ, deriv (fun t => logHk k t y) s = -2 * k * s / (1 + s ^ 2 + y ^ 2) := by
    intro s
    have hpos : 0 < 1 + s ^ 2 + y ^ 2 := by positivity
    have harg : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + y ^ 2) (2 * s) s := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s)
      simpa using (hsq.const_add 1).add_const (y ^ 2)
    have hlog : HasDerivAt (fun t : ℝ => -k * Real.log (1 + t ^ 2 + y ^ 2))
        (-k * (2 * s / (1 + s ^ 2 + y ^ 2))) s :=
      (harg.log (ne_of_gt hpos)).const_mul (-k)
    have heq : deriv (fun t => logHk k t y) s = -k * (2 * s / (1 + s ^ 2 + y ^ 2)) := hlog.deriv
    rw [heq]; ring
  simp_rw [hd1]
  have hpos : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
  have hnum : HasDerivAt (fun s : ℝ => -2 * k * s) (-2 * k) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * k)
  have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2 + y ^ 2) (2 * x) x := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x)
    simpa using (hsq.const_add 1).add_const (y ^ 2)
  rw [(hnum.fun_div hden (ne_of_gt hpos)).deriv]
  field_simp [ne_of_gt hpos]; ring

lemma sdJ0_val (i j : Fin 4) : sdJ 0 i j =
    match i.val, j.val with | 0, 1 | 2, 3 => -1 | 1, 0 | 3, 2 => 1 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl
lemma sdJ1_val (i j : Fin 4) : sdJ 1 i j =
    match i.val, j.val with | 0, 2 | 3, 1 => -1 | 1, 3 | 2, 0 => 1 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl
lemma sdJ2_val (i j : Fin 4) : sdJ 2 i j =
    match i.val, j.val with | 0, 3 | 1, 2 => -1 | 2, 1 | 3, 0 => 1 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma sdComb_eq (w : Fin 3 → ℝ) : sdComb w =
    Matrix.of ![![0, -w 0, -w 1, -w 2],
      ![w 0, 0, -w 2, w 1],
      ![w 1, w 2, 0, -w 0],
      ![w 2, -w 1, w 0, 0]] := by
  apply Matrix.ext; intro i j
  rw [sdComb, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, sdJ0_val, sdJ1_val, sdJ2_val,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
       Matrix.head_cons, Matrix.tail_cons]; try ring)

lemma cross3_0 (u v : Fin 3 → ℝ) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
lemma cross3_1 (u v : Fin 3 → ℝ) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
lemma cross3_2 (u v : Fin 3 → ℝ) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma sdComb_sq (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    sdComb u * sdComb u = -1 := by
  rw [sdComb_eq]
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
       Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq]
  · linear_combination -hu
  · ring
  · ring
  · ring
  · ring
  · linear_combination -hu
  · ring
  · ring
  · ring
  · ring
  · linear_combination -hu
  · ring
  · ring
  · ring
  · ring
  · linear_combination -hu

lemma sdComb_comm (u v : Fin 3 → ℝ) :
    (1 / 2 : ℝ) • (sdComb u * sdComb v - sdComb v * sdComb u) = sdComb (cross3 u v) := by
  rw [sdComb_eq u, sdComb_eq v, sdComb_eq (cross3 u v)]
  apply Matrix.ext; intro i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
       cross3_0, cross3_1, cross3_2]; ring)

end OMA.P_mo_409323

open OMA.P_mo_409323 OMA.S_mo_409323 in
theorem OMA.solution : type_of% @OMA.S_mo_409323.main := by
  have hj_sq : ∀ a : Fin 3, sdJ a * sdJ a = -1 ∧ (sdJ a).transpose = -sdJ a := fun a => by
    constructor <;> (apply Matrix.ext; intro i j)
    · fin_cases a
      · simp only [Fin.zero_eta, Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply,
          Fin.sum_univ_four, sdJ0_val]
        fin_cases i <;> fin_cases j <;> norm_num
      · simp only [Fin.mk_one, Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply,
          Fin.sum_univ_four, sdJ1_val]
        fin_cases i <;> fin_cases j <;> norm_num
      · simp only [Fin.reduceFinMk, Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply,
          Fin.sum_univ_four, sdJ2_val]
        fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases a
      · simp only [Fin.zero_eta, Matrix.transpose_apply, Matrix.neg_apply, sdJ0_val]
        fin_cases i <;> fin_cases j <;> norm_num
      · simp only [Fin.mk_one, Matrix.transpose_apply, Matrix.neg_apply, sdJ1_val]
        fin_cases i <;> fin_cases j <;> norm_num
      · simp only [Fin.reduceFinMk, Matrix.transpose_apply, Matrix.neg_apply, sdJ2_val]
        fin_cases i <;> fin_cases j <;> norm_num
  have hj01 : sdJ 0 * sdJ 1 = sdJ 2 := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, sdJ0_val, sdJ1_val, sdJ2_val]
    fin_cases i <;> fin_cases j <;> norm_num
  have hj12 : sdJ 1 * sdJ 2 = sdJ 0 := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, sdJ0_val, sdJ1_val, sdJ2_val]
    fin_cases i <;> fin_cases j <;> norm_num
  have hj20 : sdJ 2 * sdJ 0 = sdJ 1 := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, sdJ0_val, sdJ1_val, sdJ2_val]
    fin_cases i <;> fin_cases j <;> norm_num
  have hftc : ∀ k R : ℝ, (∫ r in (0 : ℝ)..R, 2 * r * k / (1 + r ^ 2) ^ 2) = k * (1 - 1 / (1 + R ^ 2)) := by
    intro k R
    let F : ℝ → ℝ := fun r => -k / (1 + r ^ 2)
    have hder : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (2 * r * k / (1 + r ^ 2) ^ 2) r := by
      intro r _
      have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
      have hd : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add 1
      have h := (hasDerivAt_const r (-k)).div hd (ne_of_gt hpos)
      exact h.congr_deriv (by ring)
    have hcont : Continuous (fun r : ℝ => 2 * r * k / (1 + r ^ 2) ^ 2) :=
      (continuous_const.mul continuous_id |>.mul continuous_const).div
        ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun r => by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 R)]
    dsimp [F]; ring
  refine ⟨⟨hj_sq, hj01, hj12, hj20⟩, ?_, ?_, ?_, fun k R _ => hftc k R, ?_⟩
  · intro u hu
    have hskew : (sdComb u).transpose = -sdComb u := by
      simp only [sdComb, Matrix.transpose_add, Matrix.transpose_smul, (hj_sq 0).2, (hj_sq 1).2, (hj_sq 2).2,
        smul_neg, neg_add]
    have hsq : sdComb u * sdComb u = -1 := sdComb_sq u hu
    exact ⟨hsq, by rw [hskew, neg_mul, hsq, neg_neg]⟩
  · intro u v hu
    refine ⟨by simp [dotProduct, cross3, Fin.sum_univ_three]; ring,
      fun huv => by
        simp only [dotProduct, Fin.sum_univ_three] at huv
        funext i; fin_cases i <;>
          (simp only [cross3, Pi.neg_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons];
           first
           | linear_combination -v 0 * hu + u 0 * huv
           | linear_combination -v 1 * hu + u 1 * huv
           | linear_combination -v 2 * hu + u 2 * huv),
      by exact sdComb_comm u v⟩
  · intro k x y
    have hx := deriv2_log k x y
    have hswap : (fun t => logHk k x t) = (fun t => logHk k t x) := by
      funext t; simp only [logHk]; congr 2; ring
    have hy : deriv (fun s => deriv (fun t => logHk k x t) s) y =
        -2 * k * (1 - y ^ 2 + x ^ 2) / (1 + y ^ 2 + x ^ 2) ^ 2 := by
      rw [hswap]; exact deriv2_log k y x
    rw [hx, hy, omegaFS]
    have hpos : (0 : ℝ) < 1 + x ^ 2 + y ^ 2 := by positivity
    rw [show 1 + y ^ 2 + x ^ 2 = 1 + x ^ 2 + y ^ 2 by ring]
    field_simp [ne_of_gt hpos]; ring
  · intro k
    simp_rw [hftc k]
    have ht1 : Filter.Tendsto (fun R : ℝ => 1 + R ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
    have ht2 : Filter.Tendsto (fun R : ℝ => (1 : ℝ) / (1 + R ^ 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ht1
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub ht2).const_mul k
