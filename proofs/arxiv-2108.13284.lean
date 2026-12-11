import OMAStatements.S_arxiv_2108_13284

namespace OMA.SignedSineProof

open scoped BigOperators
open OMA.S_arxiv_2108_13284

private noncomputable def score (n : ℕ) (b : Fin (n / 4) → ℤˣ) : ℝ :=
  ∑ k : Fin (n / 4), ((b k : ℤ) : ℝ) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi / n)

private theorem min_le_score (n : ℕ) (b : Fin (n / 4) → ℤˣ) :
    M n ≤ |score n b| := by
  unfold M score
  exact Finset.inf'_le _ (Finset.mem_univ b)

private theorem min_attained (n : ℕ) : ∃ b, M n = |score n b| := by
  obtain ⟨b, _, hb⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ :
      Finset (Fin (n / 4) → ℤˣ)).Nonempty) (fun b => |score n b|)
  exact ⟨b, hb⟩

private theorem sin_div_nonneg (d : ℝ) (hd : 1 ≤ d) :
    0 ≤ Real.sin (Real.pi / d) :=
  Real.sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg Real.pi_pos.le (by linarith))
    (div_le_self Real.pi_pos.le hd)

private theorem four_sines (x a : ℝ) :
    -Real.sin (x - 3 * a) + Real.sin (x - a) + Real.sin (x + a) -
        Real.sin (x + 3 * a) =
      Real.sin x * (4 * Real.sin a * Real.sin (2 * a)) := by
  have hc := Real.cos_sub_cos a (3 * a)
  have h₁ : (a + 3 * a) / 2 = 2 * a := by ring
  have h₂ : (a - 3 * a) / 2 = -a := by ring
  rw [h₁, h₂, Real.sin_neg] at hc
  rw [Real.sin_sub, Real.sin_sub, Real.sin_add, Real.sin_add]
  linear_combination 2 * Real.sin x * hc

private theorem block (n i c : ℝ) (hn : n ≠ 0) :
    (∑ r : Fin 4,
      (if r.val = 0 ∨ r.val = 3 then -c else c) *
        Real.sin ((2 * (i * 4 + (r : ℝ)) + 1) * Real.pi / (4 * n))) =
      (c * Real.sin ((2 * i + 1) * Real.pi / n)) *
        (4 * Real.sin (Real.pi / (4 * n)) * Real.sin (Real.pi / (2 * n))) := by
  let x := (2 * i + 1) * Real.pi / n
  let a := Real.pi / (4 * n)
  have h₀ : (2 * (i * 4) + 1) * Real.pi / (4 * n) = x - 3 * a := by
    dsimp [x, a]
    field_simp
    <;> ring
  have h₁ : (2 * (i * 4 + 1) + 1) * Real.pi / (4 * n) = x - a := by
    dsimp [x, a]
    field_simp
    <;> ring
  have h₂ : (2 * (i * 4 + 2) + 1) * Real.pi / (4 * n) = x + a := by
    dsimp [x, a]
    field_simp
    <;> ring
  have h₃ : (2 * (i * 4 + 3) + 1) * Real.pi / (4 * n) = x + 3 * a := by
    dsimp [x, a]
    field_simp
    <;> ring
  have ha : Real.pi / (2 * n) = 2 * a := by
    dsimp [a]
    field_simp
    <;> ring
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.val_succ]
  rw [h₀, h₁, h₂, h₃, ha]
  change _ = (c * Real.sin x) * (4 * Real.sin a * Real.sin (2 * a))
  linear_combination c * four_sines x a

private theorem recur (n : ℕ) (hn : 1 ≤ n) (hd : 4 ∣ n) :
    M (4 * n) ≤ M n *
      (4 * Real.sin (Real.pi / (4 * n)) * Real.sin (Real.pi / (2 * n))) := by
  obtain ⟨b, hb⟩ := min_attained n
  have he : n / 4 * 4 = 4 * n / 4 := by omega
  let e : (Fin (n / 4) × Fin 4) ≃ Fin (4 * n / 4) :=
    finProdFinEquiv.trans (finCongr he)
  let B (j : Fin (4 * n / 4)) : ℤˣ :=
    if (e.symm j).2.val = 0 ∨ (e.symm j).2.val = 3 then -b (e.symm j).1 else b (e.symm j).1
  let C := 4 * Real.sin (Real.pi / (4 * n)) * Real.sin (Real.pi / (2 * n))
  have hs : score (4 * n) B = score n b * C := by
    unfold score
    calc
      _ = ∑ p : Fin (n / 4) × Fin 4,
          (if p.2.val = 0 ∨ p.2.val = 3 then -((b p.1 : ℤ) : ℝ) else ((b p.1 : ℤ) : ℝ)) *
            Real.sin ((2 * ((p.1 : ℝ) * 4 + (p.2 : ℝ)) + 1) * Real.pi /
              (4 * (n : ℝ))) := by
        refine Fintype.sum_equiv e.symm _ _ ?_
        intro j
        obtain ⟨p, rfl⟩ := e.surjective j
        have hval : (e p : ℝ) = (p.1 : ℝ) * 4 + (p.2 : ℝ) := by
          change (((p.2.val + 4 * p.1.val : ℕ) : ℝ)) = _
          push_cast
          ring
        simp only [B, e.symm_apply_apply, hval, Nat.cast_mul, Nat.cast_ofNat]
        split <;> simp
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact block n i ((b i : ℤ) : ℝ) (by exact_mod_cast (show n ≠ 0 by omega))
  have hr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (sin_div_nonneg _ (by linarith))) (sin_div_nonneg _ (by linarith))
  calc
    M (4 * n) ≤ |score (4 * n) B| := min_le_score _ _
    _ = M n * C := by rw [hs, abs_mul, abs_of_nonneg hc, hb]
    _ = _ := by simp only [C, Nat.cast_mul, Nat.cast_ofNat]

private noncomputable def product (s : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 s, Real.sin (Real.pi / 2 ^ k)

private theorem product_succ (s : ℕ) : product (s + 1) =
    Real.sin (Real.pi / 2 ^ (s + 1)) * product s := by
  unfold product
  have hi : insert (s + 1) (Finset.Icc 1 s) = Finset.Icc 1 (s + 1) :=
    Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := s)
      (show 1 ≤ s + 1 by omega)
  rw [← hi, Finset.prod_insert (by simp)]

private theorem product_zero : product 0 = 1 := by
  simp [product, Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0)]

private theorem base_two : M (2 ^ 2) ≤ 2 ^ (2 - 2) * product 2 := by
  have h := min_le_score 4 (fun _ => 1)
  have hs := sin_div_nonneg 4 (by norm_num)
  norm_num [score, Fin.sum_univ_succ, -Real.sin_pi_div_four, abs_of_nonneg hs] at h
  rw [product_succ 1, product_succ 0, product_zero]
  norm_num [-Real.sin_pi_div_four, Real.sin_pi_div_two]
  exact h

private theorem base_three : M (2 ^ 3) ≤ 2 ^ (3 - 2) * product 3 := by
  have h := min_le_score 8 (fun j => if j.val = 0 then -1 else 1)
  have htrig : -Real.sin (Real.pi / 8) + Real.sin (3 * Real.pi / 8) =
      2 * Real.sin (Real.pi / 8) * Real.sin (Real.pi / 4) := by
    rw [neg_add_eq_sub, Real.sin_sub_sin]
    rw [show (3 * Real.pi / 8 - Real.pi / 8) / 2 = Real.pi / 8 by ring,
      show (3 * Real.pi / 8 + Real.pi / 8) / 2 = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  norm_num [score, Fin.sum_univ_succ, Fin.val_succ, -Real.sin_pi_div_eight] at h
  rw [htrig, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sin_div_nonneg 8 (by norm_num))) (sin_div_nonneg 4 (by norm_num)))] at h
  rw [product_succ 2, product_succ 1, product_succ 0, product_zero]
  norm_num [-Real.sin_pi_div_eight, -Real.sin_pi_div_four, Real.sin_pi_div_two]
  convert h using 1 <;> ring

private theorem recur_pow (s : ℕ) (hs : 2 ≤ s) :
    M (4 * 2 ^ s) ≤ M (2 ^ s) *
        (4 * Real.sin (Real.pi / (4 * 2 ^ s)) * Real.sin (Real.pi / (2 * 2 ^ s))) := by
  have hd : 4 ∣ (2 : ℕ) ^ s := by
    refine ⟨2 ^ (s - 2), ?_⟩
    conv_lhs => rw [show s = 2 + (s - 2) by omega, pow_add]
    norm_num
  simpa using recur (2 ^ s) (one_le_pow₀ (by decide)) hd

private theorem bound (s : ℕ) (hs : 2 ≤ s) :
    M (2 ^ s) ≤ 2 ^ (s - 2) * product s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h₂ : s = 2
    · subst s
      exact base_two
    by_cases h₃ : s = 3
    · subst s
      exact base_three
    let t := s - 2
    have ht : 2 ≤ t := by dsimp [t]; omega
    have hts : t < s := by dsimp [t]; omega
    have he : s = t + 2 := by dsimp [t]; omega
    have hsmall := ih t hts ht
    have hrec := recur_pow t ht
    have hpow₁ : (2 : ℝ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
    have hpow₂ : (2 : ℝ) ^ (t + 2) = 4 * 2 ^ t := by rw [pow_add]; ring
    have hn : (2 : ℕ) ^ (t + 2) = 4 * 2 ^ t := by rw [pow_add]; ring
    have hpos : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have hC : 0 ≤ 4 * Real.sin (Real.pi / (4 * 2 ^ t)) *
        Real.sin (Real.pi / (2 * 2 ^ t)) :=
      mul_nonneg (mul_nonneg (by norm_num) (sin_div_nonneg _ (by linarith)))
        (sin_div_nonneg _ (by linarith))
    rw [he, hn]
    refine hrec.trans ((mul_le_mul_of_nonneg_right hsmall hC).trans_eq ?_)
    rw [product_succ (t + 1), product_succ t, hpow₁, hpow₂,
      show t + 2 - 2 = (t - 2) + 2 by omega, pow_add]
    ring

end OMA.SignedSineProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13284.main :=
  ⟨OMA.SignedSineProof.recur_pow, OMA.SignedSineProof.bound⟩
