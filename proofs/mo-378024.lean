import OMAStatements.S_mo_378024
import Mathlib

open scoped BigOperators
open Finset
open OMA.S_mo_378024

namespace OMA.Mo378024

private theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [binom, Nat.choose_succ_succ, ih]

private theorem fact_eq (n : ℕ) : natFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natFact, Nat.factorial_succ, ih]

private theorem prod_eq (n : ℕ) (f : ℕ → ℕ) :
    (natProd n f : ℚ) = ∏ i ∈ range n, (f i : ℚ) := by
  induction n with
  | zero => simp [natProd]
  | succ n ih => rw [natProd, Nat.cast_mul, ih, prod_range_succ]

private def row (s a : ℕ) : ℚ := ∏ j ∈ range s, ((a : ℚ) + j + 1)

private def rect (r s d : ℕ) : ℚ := ∏ i ∈ range r, row s (d + i)

private theorem num_eq (r s d : ℕ) : (weylNum r s d : ℚ) = rect r s d := by
  simp only [weylNum, prod_eq, rect, row, Nat.cast_add, Nat.cast_one]

private theorem hook_eq (r s : ℕ) : (hookProd r s : ℚ) = rect r s 0 := by
  simpa [weylNum, hookProd] using num_eq r s 0

private theorem rect_pos (r s d : ℕ) : 0 < rect r s d := by
  apply prod_pos
  intro i hi
  apply prod_pos
  intros
  positivity

private theorem rect_symm (r s d : ℕ) : rect r s d = rect s r d := by
  simp only [rect, row, Nat.cast_add]
  rw [prod_comm]
  apply prod_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  ring

private theorem H_eq (r s d : ℕ) :
    grassmannH0 r s d = rect r s d / rect r s 0 := by
  rw [grassmannH0, num_eq, hook_eq]

private theorem D_eq (r s : ℕ) :
    grassmannDeg r s = ((r * s).factorial : ℚ) / rect r s 0 := by
  rw [grassmannDeg, fact_eq, hook_eq]

private theorem H_zero (r s : ℕ) : grassmannH0 r s 0 = 1 := by
  rw [H_eq, div_self (rect_pos r s 0).ne']

private theorem row_fact (s a : ℕ) :
    row s a * (a.factorial : ℚ) = ((a + s).factorial : ℚ) := by
  induction s with
  | zero => simp [row]
  | succ s ih =>
    rw [row, prod_range_succ]
    change row s a * ((a : ℚ) + s + 1) * (a.factorial : ℚ) = _
    rw [mul_right_comm, ih, Nat.add_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private theorem row_div (s a : ℕ) :
    row s a = ((a + s).factorial : ℚ) / a.factorial :=
  (eq_div_iff (by positivity)).2 (row_fact s a)

private theorem row_zero (s : ℕ) : row s 0 = (s.factorial : ℚ) := by
  simp [row_div]

private theorem rect_one (s d : ℕ) : rect 1 s d = row s d := by
  simp [rect]

private theorem H_line (s d : ℕ) : grassmannH0 1 s d = (binom (s + d) d : ℚ) := by
  rw [H_eq, rect_one, rect_one, row_div s d, row_zero, binom_eq, add_comm s d,
    Nat.cast_add_choose]
  rw [div_div]

private theorem D_line (s : ℕ) : grassmannDeg 1 s = 1 := by
  rw [D_eq, rect_one, row_zero, one_mul, div_self (by positivity)]

private theorem D_two (s : ℕ) :
    grassmannDeg 2 s * (s + 1 : ℚ) = (binom (2 * s) s : ℚ) := by
  rw [D_eq, binom_eq]
  have h : (2 * s).choose s = (s + s).choose s := by rw [two_mul]
  rw [h, Nat.cast_add_choose, two_mul]
  have hr : rect 2 s 0 = (s.factorial : ℚ) * ((s + 1 : ℚ) * s.factorial) := by
    simp [rect, prod_range_succ, row_div, Nat.add_comm 1 s, Nat.factorial_succ]
  rw [hr]
  have hf : (s.factorial : ℚ) ≠ 0 := by positivity
  have hs : (s + 1 : ℚ) ≠ 0 := by positivity
  field_simp

private theorem row_shift (s a : ℕ) :
    row s (a + 1) = row s a * (1 + (s : ℚ) / (a + 1)) := by
  rw [row_div, row_div, show a + 1 + s = a + s + 1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : (a + 1 : ℚ) ≠ 0 := by positivity
  have hf : (a.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

private def step (r s d : ℕ) : ℚ :=
  ∏ i ∈ range r, (1 + (s : ℚ) / ((d : ℚ) + i + 1))

private theorem H_succ (r s d : ℕ) :
    grassmannH0 r s (d + 1) = grassmannH0 r s d * step r s d := by
  have h : rect r s (d + 1) = rect r s d * step r s d := by
    unfold rect step
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [show d + 1 + i = (d + i) + 1 by omega, row_shift, Nat.cast_add]
  simp only [H_eq, h]
  ring

private theorem choose_step (r s : ℕ) :
    (((r + 1 + s).choose (r + 1) : ℕ) : ℚ) =
      ((r + s).choose r : ℚ) * (1 + (s : ℚ) / (r + 1)) := by
  rw [Nat.cast_add_choose, Nat.cast_add_choose, show r + 1 + s = r + s + 1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hr : (r + 1 : ℚ) ≠ 0 := by positivity
  have hf : (r.factorial : ℚ) ≠ 0 := by positivity
  have hs : (s.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

private theorem step_zero (r s : ℕ) :
    step r s 0 = ((r + s).choose r : ℚ) := by
  induction r with
  | zero => simp [step]
  | succ r ih =>
    rw [step, prod_range_succ]
    change step r s 0 * (1 + (s : ℚ) / ((0 : ℕ) + (r : ℚ) + 1)) = _
    simpa [ih] using (choose_step r s).symm

private theorem H_one (r s : ℕ) : grassmannH0 r s 1 = (binom (r + s) r : ℚ) := by
  simpa only [H_zero, one_mul, step_zero, binom_eq] using H_succ r s 0

private theorem step_ge_one (r s d : ℕ) : 1 ≤ step r s d := by
  apply one_le_prod
  intro i hi
  have h : 0 ≤ (s : ℚ) / ((d : ℚ) + i + 1) := by positivity
  linarith

private theorem step_succ (r s d : ℕ) :
    step (r + 1) s d = step r s d * (1 + (s : ℚ) / ((d : ℚ) + r + 1)) := by
  simp only [step, prod_range_succ]

private theorem step_bound (r s d : ℕ) (hs : 1 ≤ s) :
    step r s d ≤ 1 + (step r s 0 - 1) / ((d : ℚ) + 1) := by
  induction r with
  | zero => simp [step]
  | succ r ih =>
    rw [step_succ, step_succ r s 0, Nat.cast_zero, zero_add]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    have hr : (0 : ℚ) < (r : ℚ) + 1 := by positivity
    have hd : (0 : ℚ) < (d : ℚ) + 1 := by positivity
    have hrd : (0 : ℚ) < (d : ℚ) + r + 1 := by positivity
    have hN : (r : ℚ) + 1 ≤ step r s 0 := by
      rw [step_zero]
      exact_mod_cast (show r + 1 ≤ (r + s).choose r by
        calc
          r + 1 = (r + 1).choose r := by
            simpa using (Nat.choose_symm (show 1 ≤ r + 1 by omega)).symm
          _ ≤ (r + s).choose r := Nat.choose_le_choose r (by omega))
    have hcross : 0 ≤ (d : ℚ) * s * (step r s 0 - (r + 1)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hN)
    field_simp
    linarith only [hcross]

private theorem H_bound (r s d : ℕ) (hs : 1 ≤ s) :
    grassmannH0 r s d ≤ (binom (binom (r + s) r + d - 1) d : ℚ) := by
  rw [binom_eq, binom_eq]
  let b := (r + s).choose r - 1
  have hb : (r + s).choose r = b + 1 := by
    have := Nat.choose_pos (Nat.le_add_right r s)
    dsimp [b]
    omega
  rw [show (r + s).choose r + d - 1 = d + b by omega]
  induction d with
  | zero => simp [H_zero]
  | succ d ih =>
    rw [H_succ, choose_step]
    have hstep := step_bound r s d hs
    rw [step_zero, hb, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hstep
    exact mul_le_mul ih hstep (le_trans zero_le_one (step_ge_one r s d)) (by positivity)

private theorem choose_dims (n k : ℕ) (h : k < n) :
    (n + 1).choose (n - k) = (n + 1).choose (k + 1) := by
  have hs : n + 1 - (k + 1) = n - k := by omega
  rw [← hs, Nat.choose_symm (by omega : k + 1 ≤ n + 1)]

private theorem plucker_bound (n k d : ℕ) (h : k < n) :
    grassmannH0 (k + 1) (n - k) d ≤ (pluckerLambda n k d + 1 : ℚ) := by
  have hs : k + 1 + (n - k) = n + 1 := by omega
  have hh := H_bound (k + 1) (n - k) d (by omega)
  simp only [binom_eq, hs, ← choose_dims n k h] at hh
  simp only [pluckerLambda, binom_eq]
  let N := (n + 1).choose (n - k)
  change grassmannH0 (k + 1) (n - k) d ≤ (↑((N + d).choose d - 1) : ℚ) + 1
  have hp : 1 ≤ (N + d).choose d := Nat.choose_pos (by omega)
  have hc : (↑((N + d).choose d - 1) : ℚ) + 1 = ((N + d).choose d : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel hp
  rw [hc]
  exact hh.trans (by exact_mod_cast Nat.choose_le_choose d (show N + d - 1 ≤ N + d by omega))

private theorem lambda_eq (n k : ℕ) (h : k < n) :
    cataneseLambda n k 1 = binom (n + 1) (k + 1) - 1 ∧
    cataneseLambda n k 1 = sharpPluckerLambda n k 1 := by
  simp [cataneseLambda, sharpPluckerLambda, binom_eq, Nat.choose_one_right,
    choose_dims n k h]

private theorem H_symm (r s d : ℕ) : grassmannH0 r s d = grassmannH0 s r d := by
  rw [H_eq, H_eq, rect_symm r s d, rect_symm r s 0]

private theorem D_symm (r s : ℕ) : grassmannDeg r s = grassmannDeg s r := by
  rw [D_eq, D_eq, rect_symm r s, Nat.mul_comm r s]

private theorem D_fact (r s : ℕ) : grassmannDeg r s ≤ (natFact (r * s) : ℚ) := by
  rw [D_eq, fact_eq]
  have h : 1 ≤ (hookProd r s : ℚ) := by
    have hp : 0 < (hookProd r s : ℚ) := by
      rw [hook_eq]
      exact rect_pos r s 0
    exact_mod_cast (show 1 ≤ hookProd r s by exact_mod_cast hp)
  rw [hook_eq] at h
  exact div_le_self (by positivity) h

private theorem D_four (s : ℕ) : grassmannDeg 2 s ≤ (4 ^ s : ℚ) := by
  have hc : (binom (2 * s) s : ℚ) ≤ (4 ^ s : ℚ) := by
    rw [binom_eq, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact_mod_cast Nat.choose_le_two_pow (2 * s) s
  rw [← D_two] at hc
  have hp : 0 ≤ grassmannDeg 2 s := by
    rw [D_eq]
    exact div_nonneg (by positivity) (rect_pos 2 s 0).le
  have hm := mul_nonneg hp (Nat.cast_nonneg (α := ℚ) s)
  linarith only [hc, hm]

private theorem central_bound (m : ℕ) : 2 ^ m ≤ binom (2 * m) m := by
  rw [binom_eq, two_mul]
  have h : (2 : ℚ) ^ m ≤ step m m 0 := by
    unfold step
    calc
      (2 : ℚ) ^ m = ∏ _i ∈ range m, (2 : ℚ) := by simp
      _ ≤ _ := by
        apply prod_le_prod
        · intros
          norm_num
        · intro i hi
          have h : (i : ℚ) + 1 ≤ m := by
            exact_mod_cast (show i + 1 ≤ m from mem_range.mp hi)
          have hp : (0 : ℚ) < (0 : ℕ) + (i : ℚ) + 1 := by positivity
          have hz := (le_div_iff₀ hp).2 (show (1 : ℚ) * ((0 : ℕ) + (i : ℚ) + 1) ≤ m by
            simpa using h)
          linarith only [hz]
  rw [step_zero] at h
  exact_mod_cast h

private theorem cat_value (m : ℕ) (hm : 1 ≤ m) :
    cataneseLambda (2 * m - 1) (m - 1) 1 = binom (2 * m) m - 1 := by
  have h := (lambda_eq (2 * m - 1) (m - 1) (by omega)).1
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), Nat.sub_add_cancel hm] at h

private theorem cat_bound (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m - 1 ≤ cataneseLambda (2 * m - 1) (m - 1) 1 := by
  rw [cat_value m hm]
  exact Nat.sub_le_sub_right (central_bound m) 1

private theorem square_bound (m : ℕ) (hm : 2 ≤ m) : m ^ 2 ≤ 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h := Nat.pow_le_pow_left (show 2 * (m + 1) ≤ 3 * m by omega) 2
    rw [mul_pow, mul_pow] at h
    norm_num at h
    rw [pow_succ 3 m]
    omega

private theorem cube_bound (m : ℕ) (hm : 10 ≤ m) : m ^ 3 + 1 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h := Nat.pow_le_pow_left (show 4 * (m + 1) ≤ 5 * m by omega) 3
    rw [mul_pow, mul_pow] at h
    norm_num at h
    rw [pow_succ 2 m]
    omega

private theorem D_cat (m : ℕ) (hm : 10 ≤ m) :
    grassmannDeg m m < (3 ^ cataneseLambda (2 * m - 1) (m - 1) 1 : ℚ) := by
  have hs : ((m : ℚ) * m) ≤ (3 : ℚ) ^ m := by
    exact_mod_cast (show m * m ≤ 3 ^ m by simpa [pow_two] using square_bound m (by omega))
  have hcube := cube_bound m hm
  have he : m ^ 3 < cataneseLambda (2 * m - 1) (m - 1) 1 :=
    (show m ^ 3 < 2 ^ m - 1 by omega).trans_le (cat_bound m (by omega))
  calc
    grassmannDeg m m ≤ (natFact (m * m) : ℚ) := D_fact m m
    _ ≤ ((m : ℚ) * m) ^ (m * m) := by
      rw [fact_eq]
      exact_mod_cast Nat.factorial_le_pow (m * m)
    _ ≤ ((3 : ℚ) ^ m) ^ (m * m) := pow_le_pow_left₀ (by positivity) hs _
    _ = (3 : ℚ) ^ (m ^ 3) := by rw [← pow_mul]; ring_nf
    _ < _ := pow_lt_pow_right₀ (by norm_num) he

end OMA.Mo378024

open OMA.Mo378024

theorem OMA.solution : type_of% @OMA.S_mo_378024.main := by
  refine ⟨⟨H_symm, H_zero, H_one, H_line, ?_, ?_⟩,
    ⟨fun r s d _ hs => H_bound r s d hs, plucker_bound, lambda_eq⟩,
    ⟨D_symm, D_line, ?_, D_two, ?_, ?_, ?_⟩,
    ⟨D_four, D_fact, ?_⟩, ⟨fun m _ => central_bound m, ?_, D_cat⟩⟩
  · intro r d
    rw [H_symm, H_line]
  · norm_num [grassmannH0, weylNum, hookProd, natProd]
  · intro r
    rw [D_symm, D_line]
  · norm_num [grassmannDeg, hookProd, natProd, natFact]
  · norm_num [grassmannDeg, hookProd, natProd, natFact]
  · norm_num [grassmannDeg, hookProd, natProd, natFact]
  · intro r s
    rw [fact_eq]
    exact_mod_cast Nat.factorial_le_pow (r * s)
  · intro m hm
    exact pow_le_pow_right₀ (by norm_num) (cat_bound m hm)
